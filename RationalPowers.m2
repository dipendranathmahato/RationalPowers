-- -*- coding: utf-8 -*-
-- SPDX-License-Identifier: MIT
--
-- Copyright (c) 2026 Dipendranath Mahato
--
-- Permission is hereby granted, free of charge, to any person obtaining a copy
-- of this software and associated documentation files (the "Software"), to deal
-- in the Software without restriction, including without limitation the rights
-- to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
-- copies of the Software, and to permit persons to whom the Software is
-- furnished to do so, subject to the following conditions:
--
-- The above copyright notice and this permission notice shall be included in
-- all copies or substantial portions of the Software.
--
-- THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
-- IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
-- FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
-- AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
-- LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
-- OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
-- SOFTWARE.

newPackage(
    "RationalPowers",
    Version => "1.0",
    Date => "December 27, 2026",
    Authors => {
        {
            Name => "Dipendranath Mahato",
            Email => "dipendranath.mahato@utrgv.edu",
            HomePage => "https://dipendranathmahato.github.io/"
        }
    },
    Headline => "rational powers and rational symbolic powers of ideals",
    Keywords => {"Commutative Algebra"},
    PackageExports => {
        "Polyhedra"
    },
    PackageImports => {
        "IntegralClosure",
        "MinimalPrimes",
        "PrimaryDecomposition",
        "Saturation"
    },
    DebuggingMode => false
)

export {
    -- Rational powers
    "rationalPower",
    "isInRationalPower",
    "rationalReesAlgebra",
    "rationalPowerFiltration",
    "monomialReesValuations",
    "newtonPolyhedron",
    "jumpingNumbers",
    -- Rational symbolic and saturated powers
    "rationalSymbolicPower",
    "rationalSaturatedPower",
    "isInRationalSymbolicPower",
    "rationalSymbolicPowerFiltration",
    "monomialSymbolicReesValuations",
    "symbolicRegion",
    "symbolicJumpingNumbers"
}

--------------------------------------------------------------------
-- 1. Exponent validation and monomial utilities
--------------------------------------------------------------------

-- Reduce a non-negative rational exponent to a coprime pair (p, e)
-- with p >= 0, e >= 1.
normalizeExponent = method()
normalizeExponent QQ := (u) -> (
    if u < 0 then error "expected a non-negative rational exponent";
    (numerator u, denominator u)
)
normalizeExponent ZZ := (n) -> (
    if n < 0 then error "expected a non-negative integer exponent";
    (n, 1)
)
normalizeExponent (ZZ, ZZ) := (p, e) -> (
    if e <= 0 then error "expected a positive integer denominator";
    if p < 0 then error "expected a non-negative integer numerator";
    normalizeExponent(p / e)
)

-- True iff I is a monomial ideal in a polynomial ring over a field.
isPolyMonomialIdeal = (I) -> (
    S := ring I;
    isPolynomialRing S and isField coefficientRing S
        and (instance(I, MonomialIdeal) or I == 0 or isMonomialIdeal I)
)

-- Exponent vectors of the minimal monomial generators of a nonzero monomial ideal.
minimalMonomialExponents = (I) -> (
    M := trim(if instance(I, MonomialIdeal) then I else monomialIdeal I);
    apply(flatten entries mingens M, m -> first exponents m)
)

-- Construct a trimmed Ideal or MonomialIdeal in S from exponent vectors.
idealFromExponents = (S, expList, asMonomial) -> (
    if #expList == 0 then (
        return if asMonomial then monomialIdeal(0_S) else ideal(0_S)
    );
    xs := gens S;
    mons := apply(expList, a -> product(xs, a, (x, c) -> x^c));
    if asMonomial then trim monomialIdeal mons else trim ideal mons
)

-- Clear denominators and divide by gcd to obtain a primitive integer vector.
primitiveIntVector = (vec) -> (
    denoms := apply(vec, c -> if instance(c, QQ) then denominator c else 1);
    L := fold(lcm, 1, denoms);
    ints := apply(vec, c -> lift(c * L, ZZ));
    g := fold(gcd, 0, apply(ints, abs));
    if g == 0 then ints else apply(ints, c -> c // g)
)

-- Center c(v) = (x_i | v_i > 0) of a monomial valuation v on polynomial ring S.
monomialValuationCenter = (S, v) -> (
    activeVars := apply(select(toList(0 .. numgens S - 1), i -> v#i > 0), i -> S_i);
    if #activeVars == 0 then ideal(0_S) else ideal activeVars
)

-- Evaluate the non-negative orthant polyhedron R^n_{>= 0}.
nonNegativeOrthant = (n) -> (
    polyhedronFromHData(-(id_(ZZ^n)), map(ZZ^n, ZZ^1, 0))
)

--------------------------------------------------------------------
-- 2. Polyhedral engine for monomial ideals
--------------------------------------------------------------------

-- Rees valuations RV(I) from bounded facets of NP(I).
computeMonomialReesValuations = (I) -> (
    S := ring I;
    if not isPolyMonomialIdeal I then (
        error "expected a monomial ideal in a polynomial ring"
    );
    if I == 0 or 1_S % I == 0 then return {};
    exps := minimalMonomialExponents I;
    n := numgens S;
    NP := convexHull(transpose matrix exps, id_(ZZ^n));
    (A, b) := facets NP;
    for i from 0 to numrows A - 1 list (
        -- Polyhedra stores facets as A*u <= b, i.e., (-A)*u >= (-b).
        negRow := apply(toList(0 .. n - 1), j -> -(A_(i, j)));
        negRhs := -(b_(i, 0));
        if negRhs <= 0 then continue;
        v := primitiveIntVector negRow;
        c := min apply(exps, a -> sum(v, a, times));
        if c > 0 then (v, c) else continue
    )
)

-- Symbolic Rees valuations RV_a(I) = { v in RV(I) | c(v) <= p for some p in Ass(I) }
-- (Dey-Ha-Mahato-Mantero, Definition 4.4; Swanson-Huneke, Proposition 10.4.1).
computeSymbolicReesValuations = (I) -> (
    S := ring I;
    if not isPolyMonomialIdeal I then (
        error "expected a monomial ideal in a polynomial ring"
    );
    if I == 0 or 1_S % I == 0 then return {};
    assI := ass I;
    vals := computeMonomialReesValuations I;
    select(vals, vc -> (
        cv := monomialValuationCenter(S, vc#0);
        any(assI, p -> isSubset(cv, p))
    ))
)

-- Rational power \overline{I_{p/e}} via the height-1 Hilbert basis elements
-- of K_{p,e}(I) = cone((e_i, 0), (p*a_k, e)) \subseteq R^{n+1}_{>= 0}.
polyhedralRationalPower = (I, p, e, asMonomial) -> (
    S := ring I;
    if p == 0 or 1_S % I == 0 then (
        return if asMonomial then monomialIdeal(1_S) else ideal(1_S)
    );
    if I == 0 then (
        return if asMonomial then monomialIdeal(0_S) else ideal(0_S)
    );
    exps := minimalMonomialExponents I;
    n := numgens S;
    rayCols := (for i from 0 to n - 1 list (
        for j from 0 to n list if i == j then 1 else 0
    )) | (for a in exps list append(apply(a, c -> p * c), e));
    hb := hilbertBasis coneFromVData transpose matrix rayCols;
    genExps := for w in hb list (
        if w_(n, 0) == 1 then for i from 0 to n - 1 list lift(w_(i, 0), ZZ)
        else continue
    );
    idealFromExponents(S, genExps, asMonomial)
)

-- Rational symbolic power \overline{I_{(p/e)}} via the height-1 Hilbert basis
-- elements of the H-representation cone
--   K^s_{p,e}(I) = { (a, t) >= 0 | e*(v . a) - p*v(I)*t >= 0 for all v in RV_a(I) }.
polyhedralSymbolicPowerFromVals = (S, vals, p, e, asMonomial) -> (
    if p == 0 or #vals == 0 then (
        return if asMonomial then monomialIdeal(1_S) else ideal(1_S)
    );
    n := numgens S;
    -- coneFromHData represents { x | H*x >= 0 }.
    rows := (for i from 0 to n list (
        for j from 0 to n list if i == j then 1 else 0
    )) | (for vc in vals list (
        append(apply(vc#0, c -> e * c), -p * (vc#1))
    ));
    hb := hilbertBasis coneFromHData matrix rows;
    genExps := for w in hb list (
        if w_(n, 0) == 1 then for i from 0 to n - 1 list lift(w_(i, 0), ZZ)
        else continue
    );
    idealFromExponents(S, genExps, asMonomial)
)

polyhedralSymbolicPower = (I, p, e, asMonomial) -> (
    S := ring I;
    if p == 0 or 1_S % I == 0 then (
        return if asMonomial then monomialIdeal(1_S) else ideal(1_S)
    );
    if I == 0 then (
        return if asMonomial then monomialIdeal(0_S) else ideal(0_S)
    );
    vals := computeSymbolicReesValuations I;
    polyhedralSymbolicPowerFromVals(S, vals, p, e, asMonomial)
)

-- Exact jumping filtration over [a, b] (or (0, b] if a == 0) from a list
-- of monomial Rees valuations (either RV(I) or RV_a(I)).
monomialJumpingFiltration = (I, vals, a, b, isSymbolic) -> (
    S := ring I;
    if a < 0 or b < 0 or a > b then error "expected bounds 0 <= a <= b";
    if I == 0 or 1_S % I == 0 or b == 0 or #vals == 0 then return {};
    cList := apply(vals, vc -> vc#1);
    L := fold(lcm, 1, cList);
    cands := sort unique flatten for c in cList list (
        kMin := max(1, ceiling(a * c));
        kMax := floor(b * c);
        if kMin <= kMax then for k from kMin to kMax list k / c else {}
    );
    if #cands == 0 then return {};
    probe := last cands + 1 / (2 * L);
    pts := append(cands, probe);
    asMon := instance(I, MonomialIdeal);
    ideals := apply(pts, u -> (
        (p0, e0) := normalizeExponent u;
        if isSymbolic then polyhedralSymbolicPowerFromVals(S, vals, p0, e0, asMon)
        else polyhedralRationalPower(I, p0, e0, asMon)
    ));
    for i from 0 to #cands - 1 list (
        if ideals#i != ideals#(i + 1) then (cands#i => ideals#i) else continue
    )
)

--------------------------------------------------------------------
-- 3. UFD principal ideal shortcut (polynomial rings)
--------------------------------------------------------------------

principalUFDRationalPower = (I, p, e) -> (
    S := ring I;
    if p == 0 or 1_S % I == 0 then return ideal(1_S);
    if I == 0 then return ideal(0_S);
    f := first first entries mingens I;
    g := product(toList factor f, pf -> (
        if isUnit(pf#0) then 1_S else (pf#0)^(ceiling((pf#1 * p) / e))
    ));
    trim ideal g
)

--------------------------------------------------------------------
-- 4. General Grauert-Remmert normalization engine (arbitrary affine rings)
--------------------------------------------------------------------

-- Bbar = \bigoplus_m \overline{I_{m/e}} T^m is represented via its homogeneous
-- generators as a list of pairs (c, m) standing for c*T^m in S[T].

-- Compute the ideals {c in S : c*T^m in S[c_1 T^(m_1), ..., c_r T^(m_r)]} for m = 0..top.
algebraPieces = (S, gs, top) -> (
    pieces := new MutableList from {ideal(1_S)};
    for m from 1 to top do (
        L := for g in gs list if g#1 <= m then g#0 * pieces#(m - g#1) else continue;
        pieces#m = if #L == 0 then ideal(0_S) else trim sum L
    );
    toList pieces
)

-- Positions of the entries of L in non-decreasing order (stable).
sortedPositions = (L) -> flatten apply(sort unique L, v -> positions(L, u -> u == v))

-- Drop generators that already lie in the subalgebra generated by lower-degree ones.
pruneAlgebra = (S, gs) -> (
    kept := {};
    for g in (gs_(sortedPositions apply(gs, last))) do (
        if g#0 % last algebraPieces(S, kept, g#1) != 0 then kept = append(kept, g)
    );
    kept
)

-- Present S[c_1 T^(m_1), ...] as an affine ring B together with its inclusion into S[T].
presentAlgebra = (S, gs) -> (
    A := ambient S;
    kk := coefficientRing S;
    T := local T;
    w := local w;
    homog := isHomogeneous S and degreeLength S == 1
        and all(flatten degrees S, d -> d > 0) and all(gs, g -> isHomogeneous g#0);
    ST0 := if homog
        then kk(monoid[T, gens A, Degrees => prepend({1, 0}, apply(degrees A, d -> prepend(0, d)))])
        else kk(monoid[T, gens A]);
    ST := ST0 / (map(ST0, A, drop(gens ST0, 1))) ideal S;
    toST := map(ST, S, drop(gens ST, 1));
    degs := if homog
        then apply(gs, g -> prepend(g#1, degree g#0)) | apply(degrees A, d -> prepend(0, d))
        else toList(#gs + numgens S : {1});
    P := kk(monoid[w_0 .. w_(#gs - 1), gens A, Degrees => degs]);
    phi := map(ST, P, apply(gs, g -> toST(g#0) * ST_0^(g#1)) | drop(gens ST, 1));
    B := P / ker phi;
    (B, map(ST, B, matrix phi))
)

-- Split an element of S[T] into pairs (coefficient in S, exponent of T).
tComponents = (S, h) -> (
    back := map(S, ring h, prepend(1_S, gens S));
    apply(pairs partition(t -> first first exponents t, terms h), (m, ts) -> (back sum ts, m))
)

-- Compute generators of Bbar = \bigoplus_{m >= 0} \overline{I_{m/e}} T^m for a nonzero
-- ideal I of a normal affine domain S via the Grauert-Remmert normality criterion:
-- inverting a in I turns B into S[1/a][T], which is normal. With J = rad(f*B), V(f) = V(a),
-- B is normal iff Hom_B(J, J) = (f*J : J)/f equals B. Adjoining homogeneous T-components
-- of new fractions and iterating stops strictly at the integral closure in any characteristic.
normalizedRationalRees = (I, e) -> (
    S := ring I;
    fs := select(flatten entries mingens I, g -> g != 0);
    isPoly := isPolynomialRing S;
    a := if degreeLength S > 0 then fs#(minPosition apply(fs, g -> first degree g)) else first fs;
    root := (g, m) -> if not isPoly then g else product(toList factor g,
        pf -> if isUnit(pf#0) then 1_S else (pf#0)^(ceiling(m * pf#1 / e)));
    f := if not isPoly then a else product(toList factor a,
        pf -> if isUnit(pf#0) then 1_S else pf#0);
    gs := pruneAlgebra(S, flatten for m from 1 to e list apply(fs, g -> (if m == e then g else root(g, m), m)));
    while true do (
        (B, inc) := presentAlgebra(S, gs);
        fB := (map(B, S, drop(gens B, #gs))) f;
        J := radical ideal fB;
        hom := select(flatten entries gens((fB * J) : J), g -> g % ideal fB != 0);
        extra := apply(flatten apply(hom, g -> tComponents(S, inc g)), (c, m) -> (
            q := c // f;
            if q * f != c then error "rationalPower: internal error, fraction outside S[T]";
            (q, m)
        ));
        pieces := if #extra == 0 then {} else algebraPieces(S, gs, max apply(extra, last));
        extra = select(extra, (c, m) -> c % pieces#m != 0);
        if #extra == 0 then return (gs, B);
        gs = pruneAlgebra(S, gs | extra)
    )
)

-- Compute {\overline{I_{p/e}} : p in pList} in a normal affine domain S.
reesRationalPowersNormalDomain = (I, pList, e) -> (
    S := ring I;
    I = trim I;
    if I == 0 then return apply(pList, p -> if p == 0 then ideal(1_S) else ideal(0_S));
    if 1_S % I == 0 then return apply(pList, p -> ideal(1_S));
    if e == 1 then (
        return apply(pList, p -> if p == 0 then ideal(1_S) else trim integralClosure(I, p))
    );
    pieces := algebraPieces(S, first normalizedRationalRees(I, e), max pList);
    apply(pList, p -> pieces#p)
)

-- Compute {\overline{I_{p/e}} : p in pList} in an affine domain S (normalizing S if needed).
reesRationalPowersDomain = (I, pList, e) -> (
    S := ring I;
    if I == 0 then return apply(pList, p -> if p == 0 then ideal(1_S) else ideal(0_S));
    if 1_S % I == 0 then return apply(pList, p -> ideal(1_S));
    if isPolynomialRing S then return reesRationalPowersNormalDomain(I, pList, e);
    Sbar := integralClosure S;
    if Sbar === S then return reesRationalPowersNormalDomain(I, pList, e);
    f := S.icMap;
    JbarList := reesRationalPowersNormalDomain(trim f I, pList, e);
    apply(JbarList, Jbar -> trim preimage(f, Jbar))
)

-- Compute {\overline{I_{p/e}} : p in pList} in an arbitrary affine ring S
-- (including non-normal, reducible, and non-reduced quotient rings).
reesRationalPowersGeneral = (I, pList, e) -> (
    S := ring I;
    if isPolynomialRing S then return reesRationalPowersNormalDomain(I, pList, e);
    if 1_S % I == 0 then return apply(pList, p -> ideal(1_S));
    minP := minimalPrimes ideal(0_S);
    if #minP == 1 and minP#0 == ideal(0_S) then return reesRationalPowersDomain(I, pList, e);
    perPrime := for P in minP list (
        if isSubset(I, P) then (
            apply(pList, p -> if p == 0 then ideal(1_S) else P)
        ) else (
            (D, toD) := flattenRing(S / P);
            proj := toD * map(S / P, S);
            JDList := reesRationalPowersDomain(proj I, pList, e);
            apply(JDList, JD -> preimage(proj, JD))
        )
    );
    for idx from 0 to #pList - 1 list (
        if pList#idx == 0 then ideal(1_S)
        else trim intersect apply(perPrime, L -> L#idx)
    )
)

--------------------------------------------------------------------
-- 4b. Coefficient rings/fields unsupported by minimalPrimes & integralClosure
--------------------------------------------------------------------

-- True for towers k[a][x], number fields built with toField, and fraction fields.
needsCoefficientModel = (S) -> (
    kk := coefficientRing S;
    not isField kk or instance(kk, FractionField)
    or (not instance(kk, GaloisField) and #kk.baseRings > 0 and numgens last kk.baseRings > 0)
)

-- Return (I', back): I' lies in a ring over a supported field, and back carries
-- the rational powers of I' to those of I.
--   towers:  flatten the ring;
--   toField: k(alpha)[x] is the same ring as k[x, alpha]/(minimal polynomial);
--   frac A:  frac(A)[x] is a localization of A[x], and rational powers localize.
coefficientModel = (I) -> (
    S := ring I;
    kk := coefficientRing S;
    if not isField kk then (
        (F, toF) := flattenRing S;
        fromF := toF^-1;
        return (toF I, J -> trim fromF J)
    );
    A := last kk.baseRings;
    k0 := coefficientRing A;
    nS := numgens S;
    nA := numgens A;
    v := local v;
    Q0 := k0(monoid[v_0 .. v_(nS + nA - 1)]);
    params := apply(nA, i -> Q0_(nS + i));
    if instance(kk, FractionField) then (
        if not isPolynomialRing S or not isPolynomialRing A then
            error "rationalPower: over a fraction field, expected a polynomial ring over frac of a polynomial ring";
        AtoQ := map(Q0, A, params);
        clear := g -> (
            (mons, cfs) := coefficients g;
            cl := apply(flatten entries cfs, c -> lift(c, kk));
            d := lcm apply(cl, denominator);
            sum(flatten entries mons, cl, (m, c) -> (
                AtoQ(numerator(c * d)) * product(nS, i -> Q0_i^((first exponents m)#i))))
        );
        gensList := flatten entries gens trim I;
        lhs := if #gensList == 0 then ideal(0_Q0) else ideal apply(gensList, clear);
        fromQ := map(S, Q0, gens S | apply(gens A, t -> promote(promote(t, kk), S)));
        return (lhs, J -> trim fromQ J)
    );
    amb := ambient S;
    toQ0 := map(Q0, amb, apply(nS, i -> Q0_i) | params);
    Q := Q0 / (toQ0 ideal S + (map(Q0, ambient A, params)) ideal A);
    toQ := map(Q, S, gens Q);
    fromField := map(S, Q, gens S | apply(gens A, t -> promote(promote(t, kk), S)));
    (toQ I, J -> trim fromField J)
)

--------------------------------------------------------------------
-- 5. General rational symbolic power engine (Theorem 3.4)
--------------------------------------------------------------------

-- Given J = \overline{I_u} and assI = Ass(I), compute \overline{I_{(u)}} = sat_{K_u}(J).
saturateToSymbolic = (J, assI) -> (
    badPrimes := select(ass J, p -> not any(assI, q -> isSubset(p, q)));
    if #badPrimes == 0 then return trim J;
    trim saturate(J, intersect badPrimes)
)

-- Given J = \overline{I_u} and assI = Ass(I), intersect only primary components
-- of J whose radical is contained in some q in Ass(I).
primaryDecompToSymbolic = (J, assI) -> (
    S := ring J;
    kept := select(primaryDecomposition J, Q -> (
        p := radical Q;
        any(assI, q -> isSubset(p, q))
    ));
    if #kept == 0 then ideal(1_S) else trim intersect kept
)

--------------------------------------------------------------------
-- 6. Exported methods
--------------------------------------------------------------------

-- 6.1 Polyhedral invariants of monomial ideals

monomialReesValuations = method()
monomialReesValuations Ideal := List => (I) -> computeMonomialReesValuations I
monomialReesValuations MonomialIdeal := List => (I) -> computeMonomialReesValuations ideal I

monomialSymbolicReesValuations = method()
monomialSymbolicReesValuations Ideal := List => (I) -> computeSymbolicReesValuations I
monomialSymbolicReesValuations MonomialIdeal := List => (I) -> computeSymbolicReesValuations ideal I

newtonPolyhedron = method()
newtonPolyhedron Ideal := Polyhedron => (I) -> (
    S := ring I;
    if not isPolyMonomialIdeal I then (
        error "newtonPolyhedron: expected a monomial ideal in a polynomial ring"
    );
    if I == 0 then error "newtonPolyhedron: expected a nonzero monomial ideal";
    if 1_S % I == 0 then return nonNegativeOrthant numgens S;
    convexHull(transpose matrix minimalMonomialExponents I, id_(ZZ^(numgens S)))
)
newtonPolyhedron MonomialIdeal := Polyhedron => (I) -> newtonPolyhedron ideal I

symbolicRegion = method()
symbolicRegion Ideal := Polyhedron => (I) -> (
    S := ring I;
    if not isPolyMonomialIdeal I then (
        error "symbolicRegion: expected a monomial ideal in a polynomial ring"
    );
    if I == 0 then error "symbolicRegion: expected a nonzero monomial ideal";
    n := numgens S;
    if 1_S % I == 0 then return nonNegativeOrthant n;
    vals := computeSymbolicReesValuations I;
    if #vals == 0 then return nonNegativeOrthant n;
    A := -(id_(ZZ^n)) || matrix apply(vals, vc -> apply(vc#0, c -> -c));
    b := map(ZZ^n, ZZ^1, 0) || matrix apply(vals, vc -> {-(vc#1)});
    polyhedronFromHData(A, b)
)
symbolicRegion MonomialIdeal := Polyhedron => (I) -> symbolicRegion ideal I

-- 6.2 Normalized rational Rees algebra

rationalReesAlgebra = method()
rationalReesAlgebra (Ideal, ZZ) := Ring => (I, e) -> (
    if e <= 0 then error "rationalReesAlgebra: expected a positive integer denominator";
    S := ring I;
    if not isPolynomialRing S then (
        minP := minimalPrimes ideal(0_S);
        if #minP != 1 or minP#0 != ideal(0_S) then (
            error "rationalReesAlgebra: expected an ideal in a normal domain"
        );
        if integralClosure S =!= S then (
            error "rationalReesAlgebra: ring of the ideal is not normal"
        );
    );
    if I == 0 then error "rationalReesAlgebra: expected a nonzero ideal";
    if needsCoefficientModel S then
        error "rationalReesAlgebra: expected coefficients in QQ, ZZ/p, or a GaloisField";
    last normalizedRationalRees(trim I, e)
)

-- 6.3 Rational powers

rationalPower = method(
    Options => {
        Strategy => null
    }
)

rationalPowerDispatch = (I, p, e, opts, asMonomial) -> (
    S := ring I;
    strat := opts.Strategy;
    if strat =!= null and strat =!= "Polyhedral" and strat =!= "Rees" then (
        error("rationalPower: unknown Strategy " | toString strat
            | "; expected null, \"Polyhedral\", or \"Rees\"")
    );
    if p == 0 or 1_S % I == 0 then (
        return if asMonomial then monomialIdeal(1_S) else ideal(1_S)
    );
    if I == 0 then (
        J0 := if isPolynomialRing S and isField coefficientRing S then ideal(0_S) else trim radical ideal(0_S);
        return if asMonomial then monomialIdeal J0 else J0
    );
    isMon := isPolyMonomialIdeal I;
    if strat === "Polyhedral" then (
        if not isMon then (
            error "rationalPower: Strategy => \"Polyhedral\" requires a monomial ideal in a polynomial ring"
        );
        return polyhedralRationalPower(I, p, e, asMonomial)
    );
    if strat === null and isMon then (
        return polyhedralRationalPower(I, p, e, asMonomial)
    );
    Iideal := if instance(I, MonomialIdeal) then ideal I else I;
    if needsCoefficientModel S then (
        (I1, back) := coefficientModel Iideal;
        J1 := back rationalPower(I1, p, e);
        return if asMonomial then monomialIdeal J1 else J1
    );
    if strat === null and isPolynomialRing S and numgens trim Iideal == 1 then (
        Jufd := principalUFDRationalPower(Iideal, p, e);
        return if asMonomial then monomialIdeal Jufd else Jufd
    );
    J := trim first reesRationalPowersGeneral(Iideal, {p}, e);
    if asMonomial then monomialIdeal J else J
)

rationalPower (Ideal, QQ) := Ideal => opts -> (I, u) -> (
    (p, e) := normalizeExponent u;
    rationalPowerDispatch(I, p, e, opts, false)
)
rationalPower (Ideal, ZZ) := Ideal => opts -> (I, n) -> (
    (p, e) := normalizeExponent n;
    rationalPowerDispatch(I, p, e, opts, false)
)
rationalPower (Ideal, ZZ, ZZ) := Ideal => opts -> (I, p, e) -> (
    (p0, e0) := normalizeExponent(p, e);
    rationalPowerDispatch(I, p0, e0, opts, false)
)
rationalPower (MonomialIdeal, QQ) := MonomialIdeal => opts -> (I, u) -> (
    (p, e) := normalizeExponent u;
    rationalPowerDispatch(I, p, e, opts, true)
)
rationalPower (MonomialIdeal, ZZ) := MonomialIdeal => opts -> (I, n) -> (
    (p, e) := normalizeExponent n;
    rationalPowerDispatch(I, p, e, opts, true)
)
rationalPower (MonomialIdeal, ZZ, ZZ) := MonomialIdeal => opts -> (I, p, e) -> (
    (p0, e0) := normalizeExponent(p, e);
    rationalPowerDispatch(I, p0, e0, opts, true)
)

-- 6.4 Rational saturated powers and rational symbolic powers

rationalSaturatedPower = method()
rationalSaturatedPower (Ideal, Ideal, QQ) := Ideal => (I, K, u) -> (
    if ring I =!= ring K then error "rationalSaturatedPower: ideals must lie in the same ring";
    (p, e) := normalizeExponent u;
    trim saturate(rationalPower(I, p, e), K)
)
rationalSaturatedPower (Ideal, Ideal, ZZ) := Ideal => (I, K, n) -> (
    rationalSaturatedPower(I, K, n / 1)
)
rationalSaturatedPower (Ideal, Ideal, ZZ, ZZ) := Ideal => (I, K, p, e) -> (
    (p0, e0) := normalizeExponent(p, e);
    rationalSaturatedPower(I, K, p0 / e0)
)
rationalSaturatedPower (MonomialIdeal, MonomialIdeal, QQ) := MonomialIdeal => (I, K, u) -> (
    trim monomialIdeal rationalSaturatedPower(ideal I, ideal K, u)
)
rationalSaturatedPower (MonomialIdeal, MonomialIdeal, ZZ) := MonomialIdeal => (I, K, n) -> (
    trim monomialIdeal rationalSaturatedPower(ideal I, ideal K, n / 1)
)
rationalSaturatedPower (MonomialIdeal, MonomialIdeal, ZZ, ZZ) := MonomialIdeal => (I, K, p, e) -> (
    (p0, e0) := normalizeExponent(p, e);
    trim monomialIdeal rationalSaturatedPower(ideal I, ideal K, p0 / e0)
)

rationalSymbolicPower = method(
    Options => {
        Strategy => null
    }
)

rationalSymbolicPowerDispatch = (I, p, e, opts, asMonomial) -> (
    S := ring I;
    strat := opts.Strategy;
    if strat =!= null and strat =!= "Polyhedral"
        and strat =!= "Saturation" and strat =!= "PrimaryDecomposition" then (
        error("rationalSymbolicPower: unknown Strategy " | toString strat
            | "; expected null, \"Polyhedral\", \"Saturation\", or \"PrimaryDecomposition\"")
    );
    if p == 0 or 1_S % I == 0 then (
        return if asMonomial then monomialIdeal(1_S) else ideal(1_S)
    );
    if I == 0 then (
        J0 := if isPolynomialRing S and isField coefficientRing S then ideal(0_S) else trim radical ideal(0_S);
        return if asMonomial then monomialIdeal J0 else J0
    );
    isMon := isPolyMonomialIdeal I;
    if strat === "Polyhedral" then (
        if not isMon then (
            error "rationalSymbolicPower: Strategy => \"Polyhedral\" requires a monomial ideal in a polynomial ring"
        );
        return polyhedralSymbolicPower(I, p, e, asMonomial)
    );
    if strat === null and isMon then (
        return polyhedralSymbolicPower(I, p, e, asMonomial)
    );
    Iideal := if instance(I, MonomialIdeal) then ideal I else I;
    if needsCoefficientModel S then (
        if instance(coefficientRing S, FractionField) then
            error "rationalSymbolicPower: fraction field coefficients are supported only for monomial ideals";
        (I1, back) := coefficientModel Iideal;
        J1 := back rationalSymbolicPower(I1, p, e, Strategy => strat);
        return if asMonomial then monomialIdeal J1 else J1
    );
    if strat === null and isPolynomialRing S and numgens trim Iideal == 1 then (
        Jufd := principalUFDRationalPower(Iideal, p, e);
        return if asMonomial then monomialIdeal Jufd else Jufd
    );
    J := rationalPower(Iideal, p, e);
    assI := ass Iideal;
    res := trim if strat === "PrimaryDecomposition" then (
        primaryDecompToSymbolic(J, assI)
    ) else (
        saturateToSymbolic(J, assI)
    );
    if asMonomial then monomialIdeal res else res
)

rationalSymbolicPower (Ideal, QQ) := Ideal => opts -> (I, u) -> (
    (p, e) := normalizeExponent u;
    rationalSymbolicPowerDispatch(I, p, e, opts, false)
)
rationalSymbolicPower (Ideal, ZZ) := Ideal => opts -> (I, n) -> (
    (p, e) := normalizeExponent n;
    rationalSymbolicPowerDispatch(I, p, e, opts, false)
)
rationalSymbolicPower (Ideal, ZZ, ZZ) := Ideal => opts -> (I, p, e) -> (
    (p0, e0) := normalizeExponent(p, e);
    rationalSymbolicPowerDispatch(I, p0, e0, opts, false)
)
rationalSymbolicPower (MonomialIdeal, QQ) := MonomialIdeal => opts -> (I, u) -> (
    (p, e) := normalizeExponent u;
    rationalSymbolicPowerDispatch(I, p, e, opts, true)
)
rationalSymbolicPower (MonomialIdeal, ZZ) := MonomialIdeal => opts -> (I, n) -> (
    (p, e) := normalizeExponent n;
    rationalSymbolicPowerDispatch(I, p, e, opts, true)
)
rationalSymbolicPower (MonomialIdeal, ZZ, ZZ) := MonomialIdeal => opts -> (I, p, e) -> (
    (p0, e0) := normalizeExponent(p, e);
    rationalSymbolicPowerDispatch(I, p0, e0, opts, true)
)

-- 6.5 Membership tests

isInRationalPower = method()
isInRationalPower (RingElement, Ideal, QQ) := Boolean => (f, I, u) -> (
    if ring f =!= ring I then error "isInRationalPower: element and ideal must lie in the same ring";
    (p, e) := normalizeExponent u;
    S := ring I;
    if p == 0 or 1_S % I == 0 or f == 0 then return true;
    if isPolyMonomialIdeal I then (
        if I == 0 then return false;
        vals := computeMonomialReesValuations I;
        return all(exponents f, a -> all(vals, vc -> e * sum(a, vc#0, times) >= p * vc#1))
    );
    f % rationalPower(I, p, e) == 0
)
isInRationalPower (RingElement, Ideal, ZZ) := Boolean => (f, I, n) -> (
    isInRationalPower(f, I, n / 1)
)
isInRationalPower (RingElement, Ideal, ZZ, ZZ) := Boolean => (f, I, p, e) -> (
    (p0, e0) := normalizeExponent(p, e);
    isInRationalPower(f, I, p0 / e0)
)

isInRationalSymbolicPower = method()
isInRationalSymbolicPower (RingElement, Ideal, QQ) := Boolean => (f, I, u) -> (
    if ring f =!= ring I then error "isInRationalSymbolicPower: element and ideal must lie in the same ring";
    (p, e) := normalizeExponent u;
    S := ring I;
    if p == 0 or 1_S % I == 0 or f == 0 then return true;
    if isPolyMonomialIdeal I then (
        if I == 0 then return false;
        vals := computeSymbolicReesValuations I;
        return all(exponents f, a -> all(vals, vc -> e * sum(a, vc#0, times) >= p * vc#1))
    );
    f % rationalSymbolicPower(I, p, e) == 0
)
isInRationalSymbolicPower (RingElement, Ideal, ZZ) := Boolean => (f, I, n) -> (
    isInRationalSymbolicPower(f, I, n / 1)
)
isInRationalSymbolicPower (RingElement, Ideal, ZZ, ZZ) := Boolean => (f, I, p, e) -> (
    (p0, e0) := normalizeExponent(p, e);
    isInRationalSymbolicPower(f, I, p0 / e0)
)

-- 6.6 Jumping numbers and filtrations

jumpingNumbers = method()
jumpingNumbers (Ideal, QQ, QQ) := List => (I, a, b) -> (
    if not isPolyMonomialIdeal I then error "jumpingNumbers: expected a monomial ideal in a polynomial ring";
    apply(monomialJumpingFiltration(I, computeMonomialReesValuations I, a, b, false), first)
)
jumpingNumbers (Ideal, ZZ, ZZ) := List => (I, a, b) -> jumpingNumbers(I, a / 1, b / 1)
jumpingNumbers (Ideal, ZZ, QQ) := List => (I, a, b) -> jumpingNumbers(I, a / 1, b)
jumpingNumbers (Ideal, QQ, ZZ) := List => (I, a, b) -> jumpingNumbers(I, a, b / 1)
jumpingNumbers (Ideal, QQ) := List => (I, b) -> jumpingNumbers(I, 0 / 1, b)
jumpingNumbers (Ideal, ZZ) := List => (I, b) -> jumpingNumbers(I, 0 / 1, b / 1)

symbolicJumpingNumbers = method()
symbolicJumpingNumbers (Ideal, QQ, QQ) := List => (I, a, b) -> (
    if not isPolyMonomialIdeal I then error "symbolicJumpingNumbers: expected a monomial ideal in a polynomial ring";
    apply(monomialJumpingFiltration(I, computeSymbolicReesValuations I, a, b, true), first)
)
symbolicJumpingNumbers (Ideal, ZZ, ZZ) := List => (I, a, b) -> symbolicJumpingNumbers(I, a / 1, b / 1)
symbolicJumpingNumbers (Ideal, ZZ, QQ) := List => (I, a, b) -> symbolicJumpingNumbers(I, a / 1, b)
symbolicJumpingNumbers (Ideal, QQ, ZZ) := List => (I, a, b) -> symbolicJumpingNumbers(I, a, b / 1)
symbolicJumpingNumbers (Ideal, QQ) := List => (I, b) -> symbolicJumpingNumbers(I, 0 / 1, b)
symbolicJumpingNumbers (Ideal, ZZ) := List => (I, b) -> symbolicJumpingNumbers(I, 0 / 1, b / 1)

rationalPowerFiltration = method()
rationalPowerFiltration (Ideal, ZZ, ZZ) := List => (I, e, maxNum) -> (
    if e <= 0 then error "rationalPowerFiltration: expected a positive integer denominator";
    if maxNum < 0 then error "rationalPowerFiltration: expected a non-negative upper numerator";
    if maxNum == 0 then return {};
    asMon := instance(I, MonomialIdeal);
    if isPolyMonomialIdeal I then (
        return for p from 1 to maxNum list (
            (p0, e0) := normalizeExponent(p, e);
            (p / e) => polyhedralRationalPower(I, p0, e0, asMon)
        )
    );
    Iideal := if asMon then ideal I else I;
    if needsCoefficientModel ring Iideal then (
        (I1, back) := coefficientModel Iideal;
        return apply(rationalPowerFiltration(I1, e, maxNum), pr -> (first pr) => back last pr)
    );
    if isPolynomialRing ring Iideal and Iideal != 0 and numgens trim Iideal == 1 then (
        return for p from 1 to maxNum list (
            (p0, e0) := normalizeExponent(p, e);
            (p / e) => principalUFDRationalPower(Iideal, p0, e0)
        )
    );
    pList := toList(1 .. maxNum);
    JList := reesRationalPowersGeneral(Iideal, pList, e);
    for idx from 0 to #pList - 1 list ((pList#idx) / e) => JList#idx
)
rationalPowerFiltration (Ideal, QQ, QQ) := List => (I, a, b) -> (
    if not isPolyMonomialIdeal I then error "rationalPowerFiltration: interval form requires a monomial ideal in a polynomial ring";
    monomialJumpingFiltration(I, computeMonomialReesValuations I, a, b, false)
)
rationalPowerFiltration (Ideal, ZZ, QQ) := List => (I, a, b) -> rationalPowerFiltration(I, a / 1, b)
rationalPowerFiltration (Ideal, QQ, ZZ) := List => (I, a, b) -> rationalPowerFiltration(I, a, b / 1)
rationalPowerFiltration (Ideal, QQ) := List => (I, b) -> rationalPowerFiltration(I, 0 / 1, b)
rationalPowerFiltration (Ideal, ZZ) := List => (I, b) -> rationalPowerFiltration(I, 0 / 1, b / 1)

rationalSymbolicPowerFiltration = method()
rationalSymbolicPowerFiltration (Ideal, ZZ, ZZ) := List => (I, e, maxNum) -> (
    if e <= 0 then error "rationalSymbolicPowerFiltration: expected a positive integer denominator";
    if maxNum < 0 then error "rationalSymbolicPowerFiltration: expected a non-negative upper numerator";
    if maxNum == 0 then return {};
    S := ring I;
    asMon := instance(I, MonomialIdeal);
    if isPolyMonomialIdeal I then (
        if I == 0 then (
            return for p from 1 to maxNum list (p / e) => (if asMon then monomialIdeal(0_S) else ideal(0_S))
        );
        if 1_S % I == 0 then (
            return for p from 1 to maxNum list (p / e) => (if asMon then monomialIdeal(1_S) else ideal(1_S))
        );
        vals := computeSymbolicReesValuations I;
        return for p from 1 to maxNum list (
            (p0, e0) := normalizeExponent(p, e);
            (p / e) => polyhedralSymbolicPowerFromVals(S, vals, p0, e0, asMon)
        )
    );
    if needsCoefficientModel S then (
        return for p from 1 to maxNum list (p / e) => rationalSymbolicPower(I, p, e)
    );
    rpFilt := rationalPowerFiltration(I, e, maxNum);
    assI := ass I;
    apply(rpFilt, pr -> (first pr) => saturateToSymbolic(last pr, assI))
)
rationalSymbolicPowerFiltration (Ideal, QQ, QQ) := List => (I, a, b) -> (
    if not isPolyMonomialIdeal I then error "rationalSymbolicPowerFiltration: interval form requires a monomial ideal in a polynomial ring";
    monomialJumpingFiltration(I, computeSymbolicReesValuations I, a, b, true)
)
rationalSymbolicPowerFiltration (Ideal, ZZ, QQ) := List => (I, a, b) -> rationalSymbolicPowerFiltration(I, a / 1, b)
rationalSymbolicPowerFiltration (Ideal, QQ, ZZ) := List => (I, a, b) -> rationalSymbolicPowerFiltration(I, a, b / 1)
rationalSymbolicPowerFiltration (Ideal, QQ) := List => (I, b) -> rationalSymbolicPowerFiltration(I, 0 / 1, b)
rationalSymbolicPowerFiltration (Ideal, ZZ) := List => (I, b) -> rationalSymbolicPowerFiltration(I, 0 / 1, b / 1)

--------------------------------------------------------------------
-- 7. Documentation
--------------------------------------------------------------------

beginDocumentation()

doc ///
Key
  RationalPowers
Headline
  rational powers and rational symbolic powers of ideals
Description
  Text
    Let $R$ be an affine ring over a field and let $I \subseteq R$ be an ideal.
    For a non-negative rational number $u = p/e$ ($p \in \mathbb{Z}_{\ge 0}$,
    $e \in \mathbb{Z}_{>0}$), the $u$-th @EM "rational power"@ of $I$
    (Kirby–Mehran, Lejeune-Jalabert–Teissier, and Swanson–Huneke,
    @EM "Integral Closure of Ideals, Rings, and Modules"@, Section 10.5) is
    $$\overline{I_{p/e}} = \{ r \in R \mid r^e \in \overline{I^p} \},$$
    and the $u$-th @EM "rational symbolic power"@ of $I$
    (Dey–Hà–Mahato–Mantero, @EM "Rational Symbolic Powers of Ideals"@,
    Israel J. Math., to appear) is
    $$\overline{I_{(u)}} = \bigcap_{\mathfrak{p} \in \operatorname{Ass}(I)} \left( \overline{I_u} R_{\mathfrak{p}} \cap R \right).$$
    When $u \in \mathbb{Z}_{>0}$, $\overline{I_{(u)}}$ contains $\overline{I^{(u)}}$
    (the integral closure of the ordinary $u$-th symbolic power), and the containment
    may be strict even for $u = 1$.

    This package computes rational powers, rational symbolic powers, rational
    saturated powers $\operatorname{sat}_K(\overline{I_u}) = \overline{I_u} : K^\infty$,
    normalized rational Rees algebras, jumping numbers, and polyhedral invariants
    ($\operatorname{NP}(I)$ and $\Sigma(I)$) for both monomial ideals and arbitrary
    ideals in arbitrary affine rings over a field.
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    rationalPower(I, 2)
    rationalSymbolicPower(I, 2)
    rationalSymbolicPower(I, 3/2)
    symbolicJumpingNumbers(I, 2)
Subnodes
  :Rational powers
    rationalPower
    isInRationalPower
    rationalReesAlgebra
    rationalPowerFiltration
    monomialReesValuations
    newtonPolyhedron
    jumpingNumbers
  :Rational symbolic and saturated powers
    rationalSymbolicPower
    rationalSaturatedPower
    isInRationalSymbolicPower
    rationalSymbolicPowerFiltration
    monomialSymbolicReesValuations
    symbolicRegion
    symbolicJumpingNumbers
///

doc ///
Key
  rationalPower
  (rationalPower, Ideal, QQ)
  (rationalPower, Ideal, ZZ)
  (rationalPower, Ideal, ZZ, ZZ)
  (rationalPower, MonomialIdeal, QQ)
  (rationalPower, MonomialIdeal, ZZ)
  (rationalPower, MonomialIdeal, ZZ, ZZ)
  [rationalPower, Strategy]
Headline
  compute a rational power of an ideal
Usage
  rationalPower(I, u)
  rationalPower(I, p, e)
Inputs
  I:Ideal
    or a @TO MonomialIdeal@ in an affine ring over a field
  u:QQ
    a non-negative rational number (or a non-negative integer @TT "n"@)
  p:ZZ
    a non-negative numerator (when passed separately from @TT "e"@)
  e:ZZ
    a positive denominator
  Strategy=>String
    optional algorithm override: @TT "null"@ (automatic), @TT "\"Polyhedral\""@
    (Hilbert basis of the homogenized Newton cone for monomial ideals), or
    @TT "\"Rees\""@ (general Grauert–Remmert normalization)
Outputs
  :Ideal
    the rational power $\overline{I_{p/e}} = \{r \in R \mid r^e \in \overline{I^p}\}$
    (or a @TO MonomialIdeal@ if @TT "I"@ is a @TO MonomialIdeal@)
Description
  Text
    Computes the rational power $\overline{I_{p/e}}$ of an ideal $I$ in an affine ring $R$.

    For monomial ideals in polynomial rings, the default @TT "\"Polyhedral\""@ strategy
    computes the height-$1$ elements of the Hilbert basis of the homogenized cone
    $K_{p,e}(I) = \operatorname{cone}((\mathbf{e}_i, 0), (p\mathbf{a}_k, e))$.
    For principal ideals in polynomial rings, exact UFD factorization is used.

    For general ideals in a normal affine domain $R$, the @TT "\"Rees\""@ strategy
    starts from $B_e = R[I T^e, a T]$ (augmented with prime-factor roots when $R$ is a
    polynomial ring), normalizes it to
    $\overline{B_e} = \bigoplus_{m \ge 0} \overline{I_{m/e}} T^m$ using the
    Grauert–Remmert normality criterion $\operatorname{Hom}_B(J, J) = B$, and extracts
    the degree-$p$ component. Non-normal domains are handled via contraction from $\overline{R}$,
    reducible or non-reduced rings via intersection over minimal primes of $(0)$, and
    number fields, fraction fields, and polynomial towers via coefficient modeling.
  Example
    R = QQ[x,y]
    I = ideal(x^2, y^3)
    rationalPower(I, 1/2)
    rationalPower(I, 5/6)
    rationalPower(I, 1/2, Strategy => "Rees")
  Example
    S = QQ[x,y,z] / ideal(x*y - z^2)
    rationalPower(ideal(x), 1/2)
SeeAlso
  rationalSymbolicPower
  isInRationalPower
  rationalPowerFiltration
  rationalReesAlgebra
///

doc ///
Key
  rationalSymbolicPower
  (rationalSymbolicPower, Ideal, QQ)
  (rationalSymbolicPower, Ideal, ZZ)
  (rationalSymbolicPower, Ideal, ZZ, ZZ)
  (rationalSymbolicPower, MonomialIdeal, QQ)
  (rationalSymbolicPower, MonomialIdeal, ZZ)
  (rationalSymbolicPower, MonomialIdeal, ZZ, ZZ)
  [rationalSymbolicPower, Strategy]
Headline
  compute a rational symbolic power of an ideal
Usage
  rationalSymbolicPower(I, u)
  rationalSymbolicPower(I, p, e)
Inputs
  I:Ideal
    or a @TO MonomialIdeal@ in an affine ring over a field
  u:QQ
    a non-negative rational number (or a non-negative integer @TT "n"@, computing $\overline{I_{(n)}}$)
  p:ZZ
    a non-negative numerator
  e:ZZ
    a positive denominator
  Strategy=>String
    optional algorithm override: @TT "null"@ (automatic), @TT "\"Polyhedral\""@
    (monomial ideals via the symbolic region $\Sigma(I)$), @TT "\"Saturation\""@
    (saturation $\operatorname{sat}_{K_u}(\overline{I_u}) = \overline{I_u} : K_u^\infty$),
    or @TT "\"PrimaryDecomposition\""@ (intersecting primary components of $\overline{I_u}$
    whose radicals lie inside elements of $\operatorname{Ass}(I)$)
Outputs
  :Ideal
    the rational symbolic power
    $\overline{I_{(u)}} = \bigcap_{\mathfrak{p} \in \operatorname{Ass}(I)} (\overline{I_u} R_{\mathfrak{p}} \cap R)$
Description
  Text
    Computes the $u$-th rational symbolic power $\overline{I_{(u)}}$ of an ideal $I$
    (Dey–Hà–Mahato–Mantero, Definition 2.2).

    For monomial ideals in polynomial rings, the default @TT "\"Polyhedral\""@ strategy
    uses Theorem 4.6 and the symbolic region $\Sigma(I)$:
    $$\overline{I_{(u)}} = \langle \{ x^{\mathbf{a}} \mid \mathbf{a} \in u \cdot \Sigma(I) \cap \mathbb{Z}^n \} \rangle.$$
    For general ideals in arbitrary affine rings, the default @TT "\"Saturation\""@ strategy
    implements Theorem 3.4 by computing $J = \overline{I_u}$ and saturating with respect to
    $K_u = \bigcap \{ \mathfrak{p} \in \operatorname{Ass}(J) \mid \operatorname{grade}(\mathfrak{p}, R/I) \ge 1 \}$.
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    rationalPower(I, 2)
    rationalSymbolicPower(I, 2)
    rationalSymbolicPower(I, 3/2)
  Example
    -- Dey-Ha-Mahato-Mantero Example 2.8: \overline{I^(1)} strictly contained in \overline{I_(1)}
    R = QQ[x,y,z]
    I0 = ideal(x^3, y^3, x^2*y, x^2*z - x*y^2)
    integralClosure I0
    rationalSymbolicPower(I0, 1)
SeeAlso
  rationalPower
  rationalSaturatedPower
  isInRationalSymbolicPower
  symbolicRegion
  rationalSymbolicPowerFiltration
///

doc ///
Key
  rationalSaturatedPower
  (rationalSaturatedPower, Ideal, Ideal, QQ)
  (rationalSaturatedPower, Ideal, Ideal, ZZ)
  (rationalSaturatedPower, Ideal, Ideal, ZZ, ZZ)
  (rationalSaturatedPower, MonomialIdeal, MonomialIdeal, QQ)
  (rationalSaturatedPower, MonomialIdeal, MonomialIdeal, ZZ)
  (rationalSaturatedPower, MonomialIdeal, MonomialIdeal, ZZ, ZZ)
Headline
  compute a rational saturated power of an ideal
Usage
  rationalSaturatedPower(I, K, u)
  rationalSaturatedPower(I, K, p, e)
Inputs
  I:Ideal
    an ideal in an affine ring $R$
  K:Ideal
    an ideal of $R$ with respect to which to saturate
  u:QQ
    a non-negative rational (or integer) exponent
  p:ZZ
    a non-negative numerator
  e:ZZ
    a positive denominator
Outputs
  :Ideal
    the rational saturated power $\operatorname{sat}_K(\overline{I_u}) = \overline{I_u} : K^\infty$
Description
  Text
    Computes the $u$-th rational saturated power $\operatorname{sat}_K(\overline{I_u}) = \overline{I_u} : K^\infty$
    (Dey–Hà–Mahato–Mantero, Definition 3.1).
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    m = ideal(x, y, z)
    rationalSaturatedPower(I, m, 2)
SeeAlso
  rationalPower
  rationalSymbolicPower
///

doc ///
Key
  isInRationalPower
  (isInRationalPower, RingElement, Ideal, QQ)
  (isInRationalPower, RingElement, Ideal, ZZ)
  (isInRationalPower, RingElement, Ideal, ZZ, ZZ)
Headline
  test membership in a rational power of an ideal
Usage
  isInRationalPower(f, I, u)
  isInRationalPower(f, I, p, e)
Inputs
  f:RingElement
    an element in the ring of @TT "I"@
  I:Ideal
    an ideal in an affine ring
  u:QQ
    a non-negative rational (or integer) exponent
  p:ZZ
    a non-negative numerator
  e:ZZ
    a positive denominator
Outputs
  :Boolean
    @TT "true"@ if $f \in \overline{I_{p/e}}$, and @TT "false"@ otherwise
Description
  Text
    Tests whether $f \in \overline{I_{p/e}}$. For monomial ideals in polynomial rings,
    membership is evaluated directly from the Rees valuation inequalities of $\operatorname{NP}(I)$.
  Example
    R = QQ[x,y]
    I = ideal(x^2, y^3)
    isInRationalPower(y, I, 1/3)
    isInRationalPower(y, I, 1/2)
SeeAlso
  rationalPower
  isInRationalSymbolicPower
///

doc ///
Key
  isInRationalSymbolicPower
  (isInRationalSymbolicPower, RingElement, Ideal, QQ)
  (isInRationalSymbolicPower, RingElement, Ideal, ZZ)
  (isInRationalSymbolicPower, RingElement, Ideal, ZZ, ZZ)
Headline
  test membership in a rational symbolic power of an ideal
Usage
  isInRationalSymbolicPower(f, I, u)
  isInRationalSymbolicPower(f, I, p, e)
Inputs
  f:RingElement
    an element in the ring of @TT "I"@
  I:Ideal
    an ideal in an affine ring
  u:QQ
    a non-negative rational (or integer) exponent
  p:ZZ
    a non-negative numerator
  e:ZZ
    a positive denominator
Outputs
  :Boolean
    @TT "true"@ if $f \in \overline{I_{(u)}}$, and @TT "false"@ otherwise
Description
  Text
    Tests whether $f \in \overline{I_{(u)}}$. For monomial ideals in polynomial rings,
    membership is checked directly using the valuative criterion over $\operatorname{RV}_a(I)$
    (Dey–Hà–Mahato–Mantero, Proposition 4.5).
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    isInRationalPower(x*y*z, I, 2)
    isInRationalSymbolicPower(x*y*z, I, 2)
SeeAlso
  rationalSymbolicPower
  isInRationalPower
///

doc ///
Key
  rationalReesAlgebra
  (rationalReesAlgebra, Ideal, ZZ)
Headline
  construct the normalized rational Rees algebra of an ideal
Usage
  rationalReesAlgebra(I, e)
Inputs
  I:Ideal
    a nonzero ideal in a normal affine domain $R$
  e:ZZ
    a positive integer denominator
Outputs
  :Ring
    the integral closure $\overline{B_e} = \bigoplus_{m \ge 0} \overline{I_{m/e}} T^m$
Description
  Text
    For a nonzero ideal $I$ in a normal affine domain $R$ and an integer $e \ge 1$,
    constructs the graded Rees-extension domain $B_e = R[I T^e, a T] \subseteq R[T]$
    (where $a \in I$ is nonzero) and returns its integral closure
    $\overline{B_e} = \bigoplus_{m \ge 0} \overline{I_{m/e}} T^m$.
  Example
    R = QQ[x,y]
    I = ideal(x^2, y^3)
    Bbar = rationalReesAlgebra(I, 2)
    degrees Bbar
SeeAlso
  rationalPower
  rationalPowerFiltration
///

doc ///
Key
  rationalPowerFiltration
  (rationalPowerFiltration, Ideal, ZZ, ZZ)
  (rationalPowerFiltration, Ideal, QQ, QQ)
  (rationalPowerFiltration, Ideal, ZZ, QQ)
  (rationalPowerFiltration, Ideal, QQ, ZZ)
  (rationalPowerFiltration, Ideal, QQ)
  (rationalPowerFiltration, Ideal, ZZ)
Headline
  compute a filtration of rational powers of an ideal
Usage
  rationalPowerFiltration(I, e, maxNum)
  rationalPowerFiltration(I, a, b)
  rationalPowerFiltration(I, b)
Inputs
  I:Ideal
    an ideal in an affine ring
  e:ZZ
    a positive integer denominator (for fixed-denominator filtration)
  maxNum:ZZ
    the largest numerator $m$ (returns $\overline{I_{1/e}}, \dots, \overline{I_{m/e}}$)
  a:QQ
    lower endpoint of a rational interval (for monomial ideals)
  b:QQ
    upper endpoint of a rational interval (for monomial ideals)
Outputs
  :List
    a list of pairs @TT "u => I_u"@ ordered by increasing $u$
Description
  Text
    When called with two integers @TT "(I, e, maxNum)"@, computes the filtration
    $\{1/e \Rightarrow \overline{I_{1/e}}, \dots, \text{maxNum}/e \Rightarrow \overline{I_{\text{maxNum}/e}}\}$
    for any ideal $I$, normalizing $B_e$ only once for general ideals.

    When called with rational interval endpoints @TT "(I, a, b)"@ (at least one a @TO QQ@)
    or @TT "(I, b)"@ on a monomial ideal $I$, returns the exact jumping filtration
    over $[a, b]$ (or $(0, b]$ when $a = 0$).
  Example
    R = QQ[x,y]
    I = ideal(x^2, y^3)
    rationalPowerFiltration(I, 0/1, 1/1)
SeeAlso
  rationalPower
  rationalSymbolicPowerFiltration
  jumpingNumbers
///

doc ///
Key
  rationalSymbolicPowerFiltration
  (rationalSymbolicPowerFiltration, Ideal, ZZ, ZZ)
  (rationalSymbolicPowerFiltration, Ideal, QQ, QQ)
  (rationalSymbolicPowerFiltration, Ideal, ZZ, QQ)
  (rationalSymbolicPowerFiltration, Ideal, QQ, ZZ)
  (rationalSymbolicPowerFiltration, Ideal, QQ)
  (rationalSymbolicPowerFiltration, Ideal, ZZ)
Headline
  compute a filtration of rational symbolic powers of an ideal
Usage
  rationalSymbolicPowerFiltration(I, e, maxNum)
  rationalSymbolicPowerFiltration(I, a, b)
  rationalSymbolicPowerFiltration(I, b)
Inputs
  I:Ideal
    an ideal in an affine ring
  e:ZZ
    a positive integer denominator (for fixed-denominator filtration)
  maxNum:ZZ
    the largest numerator $m$ (returns $\overline{I_{(1/e)}}, \dots, \overline{I_{(m/e)}}$)
  a:QQ
    lower endpoint of a rational interval (for monomial ideals)
  b:QQ
    upper endpoint of a rational interval (for monomial ideals)
Outputs
  :List
    a list of pairs @TT "u => I_{(u)}"@ ordered by increasing $u$
Description
  Text
    When called with two integers @TT "(I, e, maxNum)"@, computes the filtration
    $\{1/e \Rightarrow \overline{I_{(1/e)}}, \dots, \text{maxNum}/e \Rightarrow \overline{I_{(\text{maxNum}/e)}}\}$
    for any ideal $I$ (normalizing $B_e$ once for general ideals and saturating each piece).

    When called with rational interval bounds @TT "(I, a, b)"@ or @TT "(I, b)"@ on a
    monomial ideal $I$, returns the exact symbolic jumping filtration over $[a, b]$
    (or $(0, b]$ when $a = 0$).
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    rationalSymbolicPowerFiltration(I, 0/1, 2/1)
SeeAlso
  rationalSymbolicPower
  rationalPowerFiltration
  symbolicJumpingNumbers
///

doc ///
Key
  monomialReesValuations
  (monomialReesValuations, Ideal)
  (monomialReesValuations, MonomialIdeal)
Headline
  compute the Rees valuations of a monomial ideal
Usage
  monomialReesValuations I
Inputs
  I:Ideal
    a monomial ideal in a polynomial ring
Outputs
  :List
    a list of pairs @TT "(v, c)"@ where @TT "v"@ is a primitive non-negative integer
    weight vector and @TT "c = v(I)"@ is the minimum value of @TT "v"@ on @TT "I"@
Description
  Text
    Computes the Rees valuations $\operatorname{RV}(I)$ of a monomial ideal
    $I \subseteq k[x_1, \dots, x_n]$ from the bounded facets of its
    Newton polyhedron $\operatorname{NP}(I)$.
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    monomialReesValuations I
SeeAlso
  monomialSymbolicReesValuations
  newtonPolyhedron
  jumpingNumbers
///

doc ///
Key
  monomialSymbolicReesValuations
  (monomialSymbolicReesValuations, Ideal)
  (monomialSymbolicReesValuations, MonomialIdeal)
Headline
  compute the symbolic Rees valuations of a monomial ideal
Usage
  monomialSymbolicReesValuations I
Inputs
  I:Ideal
    a monomial ideal in a polynomial ring
Outputs
  :List
    the subset $\operatorname{RV}_a(I) = \{v \in \operatorname{RV}(I) \mid c(v) \subseteq \mathfrak{p} \text{ for some } \mathfrak{p} \in \operatorname{Ass}(I)\}$,
    returned as pairs @TT "(v, c)"@ with @TT "c = v(I)"@
Description
  Text
    Extracts the subset $\operatorname{RV}_a(I) \subseteq \operatorname{RV}(I)$
    governing the rational symbolic powers $\overline{I_{(u)}}$ of a monomial ideal $I$
    (Dey–Hà–Mahato–Mantero, Definition 4.4 and Proposition 4.5).
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    monomialReesValuations I
    monomialSymbolicReesValuations I
SeeAlso
  monomialReesValuations
  symbolicRegion
  rationalSymbolicPower
///

doc ///
Key
  newtonPolyhedron
  (newtonPolyhedron, Ideal)
  (newtonPolyhedron, MonomialIdeal)
Headline
  compute the Newton polyhedron of a monomial ideal
Usage
  newtonPolyhedron I
Inputs
  I:Ideal
    a nonzero monomial ideal in a polynomial ring $k[x_1, \dots, x_n]$
Outputs
  :Polyhedron
    the Newton polyhedron $\operatorname{NP}(I) = \operatorname{conv}(\{\mathbf{a} \in \mathbb{Z}_{\ge 0}^n \mid x^{\mathbf{a}} \in I\}) + \mathbb{R}_{\ge 0}^n$
Description
  Text
    Constructs the Newton polyhedron $\operatorname{NP}(I)$ of a monomial ideal $I$
    as a @TO Polyhedron@. For every positive rational number $u$,
    $$\overline{I_u} = \langle \{ x^{\mathbf{a}} \mid \mathbf{a} \in u \cdot \operatorname{NP}(I) \cap \mathbb{Z}^n \} \rangle.$$
    Compare with @TO symbolicRegion@, which returns $\Sigma(I) \supseteq \operatorname{NP}(I)$.
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    NP = newtonPolyhedron I
    vertices NP
    facets NP
SeeAlso
  symbolicRegion
  monomialReesValuations
  rationalPower
///

doc ///
Key
  symbolicRegion
  (symbolicRegion, Ideal)
  (symbolicRegion, MonomialIdeal)
Headline
  compute the symbolic region of a monomial ideal
Usage
  symbolicRegion I
Inputs
  I:Ideal
    a nonzero monomial ideal in a polynomial ring $k[x_1, \dots, x_n]$
Outputs
  :Polyhedron
    the rational convex polyhedron
    $\Sigma(I) = \bigcap_{v \in \operatorname{RV}_a(I)} \{\mathbf{a} \in \mathbb{R}_{\ge 0}^n \mid v(x^{\mathbf{a}}) \ge v(I)\}$
Description
  Text
    Constructs the symbolic region $\Sigma(I)$ of a monomial ideal $I$
    (Dey–Hà–Mahato–Mantero, Section 4). For every positive rational number $u$,
    $$\overline{I_{(u)}} = \langle \{ x^{\mathbf{a}} \mid \mathbf{a} \in u \cdot \Sigma(I) \cap \mathbb{Z}^n \} \rangle.$$
    When $I$ is squarefree, $\Sigma(I)$ agrees with the symbolic polyhedron of
    Cooper–Embree–Hà–Hoefel.
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    P = symbolicRegion I
    vertices P
    facets P
SeeAlso
  newtonPolyhedron
  monomialSymbolicReesValuations
  rationalSymbolicPower
///

doc ///
Key
  jumpingNumbers
  (jumpingNumbers, Ideal, QQ, QQ)
  (jumpingNumbers, Ideal, ZZ, ZZ)
  (jumpingNumbers, Ideal, ZZ, QQ)
  (jumpingNumbers, Ideal, QQ, ZZ)
  (jumpingNumbers, Ideal, QQ)
  (jumpingNumbers, Ideal, ZZ)
Headline
  compute the jumping numbers of the rational power filtration of a monomial ideal
Usage
  jumpingNumbers(I, b)
  jumpingNumbers(I, a, b)
Inputs
  I:Ideal
    a monomial ideal in a polynomial ring
  a:QQ
    optional lower bound (defaults to $0$, giving $(0, b]$)
  b:QQ
    upper bound
Outputs
  :List
    a sorted list of rational numbers $u$ in $[a, b]$ (or $(0, b]$ if $a = 0$)
    at which the left-continuous filtration $r \mapsto \overline{I_r}$ strictly drops
Description
  Text
    Computes the jumping exponents (discontinuity points) of the left-continuous
    rational power filtration $r \mapsto \overline{I_r}$ on the specified interval.
  Example
    R = QQ[x,y]
    I = ideal(x^2, y^3)
    jumpingNumbers(I, 1)
SeeAlso
  symbolicJumpingNumbers
  rationalPowerFiltration
///

doc ///
Key
  symbolicJumpingNumbers
  (symbolicJumpingNumbers, Ideal, QQ, QQ)
  (symbolicJumpingNumbers, Ideal, ZZ, ZZ)
  (symbolicJumpingNumbers, Ideal, ZZ, QQ)
  (symbolicJumpingNumbers, Ideal, QQ, ZZ)
  (symbolicJumpingNumbers, Ideal, QQ)
  (symbolicJumpingNumbers, Ideal, ZZ)
Headline
  compute the jumping numbers of the rational symbolic power filtration of a monomial ideal
Usage
  symbolicJumpingNumbers(I, b)
  symbolicJumpingNumbers(I, a, b)
Inputs
  I:Ideal
    a monomial ideal in a polynomial ring
  a:QQ
    optional lower bound (defaults to $0$, giving $(0, b]$)
  b:QQ
    upper bound
Outputs
  :List
    a sorted list of rational numbers $u$ in $[a, b]$ (or $(0, b]$ if $a = 0$)
    at which the left-continuous filtration $r \mapsto \overline{I_{(r)}}$ strictly drops
Description
  Text
    Computes the jumping exponents of the left-continuous rational symbolic power
    filtration $r \mapsto \overline{I_{(r)}}$ for a monomial ideal $I$.
  Example
    R = QQ[x,y,z]
    I = ideal(x*y, y*z, z*x)
    jumpingNumbers(I, 2)
    symbolicJumpingNumbers(I, 2)
SeeAlso
  jumpingNumbers
  rationalSymbolicPowerFiltration
///

--------------------------------------------------------------------
-- 8. Unit tests (run via check "RationalPowers")
--------------------------------------------------------------------

TEST ///
-- 1. Monomial ideals: Polyhedral vs Rees cross-checks and foundational properties
R = QQ[x,y]
I = ideal(x^2, y^3)

assert(rationalPower(I, 0) == ideal(1_R))
assert(rationalPower(I, 1/6) == ideal(x, y))
assert(rationalPower(I, 1/3) == ideal(x, y))
assert(rationalPower(I, 1/2) == ideal(x, y^2))
assert(rationalPower(I, 2/3) == ideal(x^2, x*y, y^2))
assert(rationalPower(I, 5/6) == ideal(x^2, x*y, y^3))
assert(rationalPower(I, 1) == ideal(x^2, x*y^2, y^3))
assert(rationalPower(I, 1) == integralClosure I)
assert(rationalPower(I, 2) == integralClosure(I, 2))

for u in {1/3, 1/2, 2/3, 5/6, 4/3} do (
    Jpoly := rationalPower(I, u, Strategy => "Polyhedral");
    Jrees := rationalPower(I, u, Strategy => "Rees");
    assert(Jpoly == Jrees);
    assert(integralClosure Jpoly == Jpoly);
)

-- Independence of fraction representation, order reversal, and multiplicativity
assert(rationalPower(I, 1, 2) == rationalPower(I, 2, 4))
assert(rationalPower(I, 2, 3) == rationalPower(I, 6, 9))
assert(isSubset(rationalPower(I, 2/3), rationalPower(I, 1/2)))
assert(isSubset(rationalPower(I, 1/2) * rationalPower(I, 2/3), rationalPower(I, 7/6)))

-- MonomialIdeal return-type preservation
M = monomialIdeal(x^2, y^3)
Mhalf = rationalPower(M, 1/2)
assert(instance(Mhalf, MonomialIdeal))
assert(Mhalf == monomialIdeal(x, y^2))
///

TEST ///
-- 2. Rees valuations, jumping numbers, filtrations, and membership
R = QQ[x,y]
I = ideal(x^2, y^3)
assert(monomialReesValuations I == {({3, 2}, 6)})
assert(jumpingNumbers(I, 1) == {1/3, 1/2, 2/3, 5/6, 1/1})
assert(jumpingNumbers(I, 1/2, 1) == {1/2, 2/3, 5/6, 1/1})

assert(isInRationalPower(y, I, 1/3))
assert(not isInRationalPower(y, I, 1/2))
assert(isInRationalPower(x*y, I, 5/6))
assert(not isInRationalPower(x*y, I, 1))

S = QQ[x,y,z]
K = ideal(x^3, x*y, y^4, z^2)
assert(rationalPower(K, 1/2, Strategy => "Polyhedral") == rationalPower(K, 1/2, Strategy => "Rees"))

K2 = ideal(x^4, x*y^2, y^5, z^3)
assert(#(monomialReesValuations K2) >= 2)
filt = rationalPowerFiltration(K2, 0/1, 1/2)
assert(#filt == #(jumpingNumbers(K2, 1/2)))
for pr in filt do assert(pr#1 == rationalPower(K2, pr#0))
///

TEST ///
-- 3. Non-monomial, non-homogeneous, principal UFD, and positive-characteristic ideals
R = QQ[x,y]

J = ideal(x^2 - y^3, x*y)
Jhalf = rationalPower(J, 1/2)
assert(Jhalf == ideal(x, y^2))
assert(all(flatten entries gens Jhalf, f -> f^2 % integralClosure J == 0))
assert(isInRationalPower(x, J, 1/2))
assert(not isInRationalPower(y, J, 1/2))

NH = ideal(x^2 - y, x*y)
NHhalf = rationalPower(NH, 1/2)
assert(NHhalf == ideal(y, x^2))
assert(all(flatten entries gens NHhalf, f -> f^2 % integralClosure NH == 0))

P = ideal((x^2 - y)^3 * (x + y)^2)
assert(rationalPower(P, 1/2) == ideal((x^2 - y)^2 * (x + y)))
assert(rationalPower(P, 1/2) == rationalPower(P, 1/2, Strategy => "Rees"))

F = rationalPowerFiltration(J, 2, 3)
assert(#F == 3)
assert(F#0#0 == 1/2 and F#0#1 == rationalPower(J, 1/2))
assert(F#1#0 == 1/1 and F#1#1 == rationalPower(J, 1))
assert(F#2#0 == 3/2 and F#2#1 == rationalPower(J, 3/2))

R2 = ZZ/2[x,y]
assert(rationalPower(ideal(x^2 + y^3, x*y), 1/2) == ideal(x, y^2))
R3 = ZZ/3[x,y]
assert(rationalPower(ideal(x^3 + y^4, x*y^2), 1/3) == ideal(x, y^2))
///

TEST ///
-- 4. Singular quotient rings, reducible/non-reduced rings, boundary cases, and rationalReesAlgebra
S1 = QQ[x,y,z] / ideal(x*y - z^2)
assert(rationalPower(ideal(x), 1/2) == ideal(x, z))

S2 = QQ[x,y] / ideal(y^2 - x^3)
assert(rationalPower(ideal(x), 1/2) == ideal(x, y))
assert(rationalPower(ideal(x), 3/2) == ideal(y, x^2))

S3 = QQ[x,y] / ideal(x*y)
assert(rationalPower(ideal(x^2, y^2), 1/2) == ideal(x, y))

S4 = QQ[x,y] / ideal(x^2)
assert(rationalPower(ideal(y^2), 1/2) == ideal(x, y))
assert(rationalPower(ideal(0_S4), 1/2) == ideal(x))

R1 = QQ[t]
assert(rationalPower(ideal(t^5), 1/2) == ideal(t^3))
assert(rationalPower(ideal(0_R1), 1/2) == ideal(0_R1))
assert(rationalPower(ideal(1_R1), 1/2) == ideal(1_R1))
assert(rationalPower(ideal(0_R1), 0) == ideal(1_R1))

R2 = QQ[x,y]
Bbar = rationalReesAlgebra(ideal(x^2, y^3), 2)
assert(isRing Bbar)
///

TEST ///
-- 5. Rational symbolic powers: Dey-Ha-Mahato-Mantero Examples 2.5, 2.8 & Theorems 2.12, 3.4, 4.6
R2 = QQ[x,y]
I1 = ideal(x*y^5, x^2*y^2, x^4*y)
assert(rationalPower(I1, 4/3) == ideal(x^3*y^3, x^4*y^2, x^2*y^5))
assert(rationalSymbolicPower(I1, 4/3) == rationalPower(I1, 4/3))
assert(rationalSymbolicPower(I1, 4/3, Strategy => "Saturation") == rationalSymbolicPower(I1, 4/3, Strategy => "Polyhedral"))

-- Example 2.5 & Theorem 2.12: I = (xy, yz, zx)
R3 = QQ[x,y,z]
I25 = ideal(x*y, y*z, z*x)
assert(rationalPower(I25, 2) != rationalSymbolicPower(I25, 2))
assert(rationalSymbolicPower(I25, 2) == ideal(x^2*y^2, y^2*z^2, z^2*x^2, x*y*z))
assert(rationalSymbolicPower(I25, 1/2) == I25)
assert(rationalSymbolicPower(I25, 3/2) == rationalSymbolicPower(I25, 2))
assert(rationalSymbolicPower(I25, 5/3) == rationalSymbolicPower(I25, 2))
assert(symbolicJumpingNumbers(I25, 2) == {1/1, 2/1})

for u in {1/2, 3/2, 2/1} do (
    s1 := rationalSymbolicPower(I25, u, Strategy => "Polyhedral");
    s2 := rationalSymbolicPower(I25, u, Strategy => "Saturation");
    s3 := rationalSymbolicPower(I25, u, Strategy => "PrimaryDecomposition");
    assert(s1 == s2 and s2 == s3);
)

-- Definition 3.1: rational saturated power
assert(rationalSaturatedPower(I25, ideal(x, y, z), 2) == rationalSymbolicPower(I25, 2))

-- Membership
assert(not isInRationalPower(x*y*z, I25, 2))
assert(isInRationalSymbolicPower(x*y*z, I25, 2))

-- Symbolic region \Sigma(I) and Newton polyhedron NP(I)
P25 = symbolicRegion I25
NP25 = newtonPolyhedron I25
assert(instance(P25, Polyhedron) and instance(NP25, Polyhedron))
assert(contains(P25, NP25))

-- MonomialIdeal return-type preservation
M25 = monomialIdeal(x*y, y*z, z*x)
M25s = rationalSymbolicPower(M25, 2)
assert(instance(M25s, MonomialIdeal))
assert(M25s == monomialIdeal(x^2*y^2, y^2*z^2, z^2*x^2, x*y*z))

-- Example 2.8 (r = 0): \overline{I[0]^(1)} = \overline{I[0]} strictly contained in \overline{I[0]_(1)}
I0 = ideal(x^3, y^3, x^2*y, x^2*z - x*y^2)
assert(integralClosure I0 == ideal(x^3, y^3, x^2*y, x^2*z, x*y^2))
assert(rationalSymbolicPower(I0, 1) == ideal(x^2, y^3, x*y^2))
assert(rationalSymbolicPower(I0, 1, Strategy => "PrimaryDecomposition") == ideal(x^2, y^3, x*y^2))
assert(integralClosure I0 != rationalSymbolicPower(I0, 1))
///

TEST ///
-- 6. Embedded primes, binomial expansion (Theorem 3.16), filtrations, and quotient rings
R4 = QQ[x,y,z,w]
Iemb = intersect(ideal(x*y, y*z, z*x), ideal(x^4, y^4, z^4, w^4))
for u in {1/2, 1/1, 2/1} do (
    assert(rationalSymbolicPower(Iemb, u, Strategy => "Polyhedral")
        == rationalSymbolicPower(Iemb, u, Strategy => "Saturation"));
    assert(rationalSymbolicPower(Iemb, u) == rationalPower(Iemb, u));
)
assert(not isInRationalSymbolicPower(x*y*z*w^10, Iemb, 2))

-- Theorem 3.16: Binomial expansion for rational symbolic powers of mixed sums
Rmix = QQ[x,y,a,b]
I1 = ideal(x^2, y^3)
I2 = ideal(a^2, b^2)
assert(rationalSymbolicPower(I1 + I2, 1)
    == sum(0 .. 6, k -> rationalSymbolicPower(I1, k/6) * rationalSymbolicPower(I2, (6 - k)/6)))
assert(rationalSymbolicPower(I1 + I2, 5/6)
    == sum(0 .. 5, k -> rationalSymbolicPower(I1, k/6) * rationalSymbolicPower(I2, (5 - k)/6)))

-- Non-monomial fixed-denominator symbolic filtration
R3 = QQ[x,y,z]
I0 = ideal(x^3, y^3, x^2*y, x^2*z - x*y^2)
Fsym = rationalSymbolicPowerFiltration(I0, 2, 2)
assert(#Fsym == 2)
assert(Fsym#0#0 == 1/2 and Fsym#0#1 == rationalSymbolicPower(I0, 1/2))
assert(Fsym#1#0 == 1/1 and Fsym#1#1 == rationalSymbolicPower(I0, 1))

-- Monomial symbolic jumping filtration
I = ideal(x^2*y, y^2*z, z^2*x)
Fs = rationalSymbolicPowerFiltration(I, 0/1, 2/1)
assert(#Fs == #(symbolicJumpingNumbers(I, 2)))
for pr in Fs do (
    assert(pr#1 == rationalSymbolicPower(I, pr#0));
    assert(pr#1 == rationalSymbolicPower(I, pr#0, Strategy => "Saturation"));
)

-- Quotient ring rational symbolic power
Scone = QQ[x,y,z] / ideal(x*y - z^2)
assert(rationalSymbolicPower(ideal(x), 1/2) == ideal(x, z))
assert(rationalSymbolicPower(ideal(x), 1/2, Strategy => "PrimaryDecomposition") == ideal(x, z))
///

TEST ///
-- 7. Repeated common factors, coordinate changes, number/fraction fields, towers, nodal curve
R = QQ[x,y]
I = ideal((x+y)^3, (x+y)^2*y)
assert(rationalPower(I, 1/3) == ideal(x+y))
assert(isInRationalPower(x+y, I, 1/3))

f = map(R, R, {x+y, x-y})
for l in {(ideal(x^4, x^3*y), 1/3), (ideal(x^3, x*y^3), 1/3), (ideal(x^2*y, x*y^3), 4/3)} do
    assert(rationalPower(f l#0, l#1) == f rationalPower(l#0, l#1))

-- Repeated factors in positive characteristic
R2 = ZZ/2[x,y]
assert(rationalPower(ideal((x+y)^2, (x+y)*y^2), 1/2) == ideal(x+y))
R3 = ZZ/3[x,y]
assert(rationalPower(ideal((x+y)^3, (x+y)^2*y), 1/3) == ideal(x+y))

-- Filtration with ZZ bound and zero ideal
assert(rationalPowerFiltration(ideal(x^2, y^3), 1) === rationalPowerFiltration(ideal(x^2, y^3), 1/1))
assert(#rationalSymbolicPowerFiltration(ideal(x^2, y^3), 1) == 5)
assert(jumpingNumbers(ideal(0_R), 1) == {})

-- Number field (toField)
K = toField(QQ[i]/(i^2+1))
S = K[x,y]
J = ideal(x^2 + i*y^3, x*y)
assert(rationalPower(J, 1/2) == ideal(x, y^2))
assert(rationalPower(J, 1) == ideal(x^2, x*y, y^3))

-- Fraction field (frac) including 1/t and zero ideal with Strategy => "Rees"
F = frac(QQ[t])
Rf = F[x,y]
assert(rationalPower(ideal(x^2 + t*y^3, x*y), 1/2) == ideal(x, y^2))
assert(rationalPower(ideal(x^2 + (1/t)*y^3, x*y), 1/2) == ideal(x, y^2))
assert(rationalPower(ideal(0_Rf), 1/2, Strategy => "Rees") == ideal(0_Rf))

-- Polynomial tower (non-field coefficient ring)
T = (QQ[a])[x,y]
assert(rationalPower(ideal(a^2*x^2, y^2), 1/2) == ideal(a*x, y))

-- Non-homogeneous singular nodal curve and non-variable generator on cone
C = QQ[x,y] / ideal(y^2 - x^2*(x+1))
assert(rationalPower(ideal(x_C), 1/2) == ideal(x_C, y_C))
assert(rationalPower(ideal(x_C), 3/2) == ideal(x_C^2, x_C*y_C, y_C^2))

Scone = QQ[x,y,z] / ideal(x*y - z^2)
assert(rationalPower(ideal(x + y + 2*z), 1/2) == ideal(x + z, y + z))
///

end
