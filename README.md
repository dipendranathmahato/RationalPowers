# RationalPowers

A *Macaulay2* package by **Dipendranath Mahato** for computing:

- **Rational powers** $\overline{I_{p/e}} = \{ r \in R \mid r^e \in \overline{I^p} \}$ (Kirby–Mehran, Lejeune-Jalabert–Teissier, Swanson–Huneke),
- **Rational symbolic powers** $\overline{I_{(u)}} = \bigcap_{\mathfrak{p} \in \operatorname{Ass}(I)} (\overline{I_u} R_{\mathfrak{p}} \cap R)$ and **rational saturated powers** $\operatorname{sat}_K(\overline{I_u}) = \overline{I_u} : K^\infty$ (Dey–Hà–Mahato–Mantero, *Israel J. Math.*, to appear).

## Exported Functions

### Rational Powers
- `rationalPower(I, u)` / `rationalPower(I, p, e)` — computes $\overline{I_u}$ (`Strategy => "Polyhedral"` for monomial ideals via homogenized Newton cones, UFD factorization for principal ideals in polynomial rings, or `Strategy => "Rees"` via characteristic-free Grauert–Remmert normalization of $\overline{R[I T^e, a T]}$ for arbitrary ideals in arbitrary affine rings, including over number fields, fraction fields, and polynomial towers).
- `isInRationalPower(f, I, u)` — tests membership $f \in \overline{I_u}$.
- `rationalReesAlgebra(I, e)` — returns $\overline{B_e} = \bigoplus_{m \ge 0} \overline{I_{m/e}} T^m$ for a nonzero ideal in a normal affine domain.
- `rationalPowerFiltration` — fixed-denominator filtration `(I, e, maxNum)` (normalizing $B_e$ once) or monomial jumping filtration `(I, a, b)`.
- `monomialReesValuations(I)` — extracts primitive Rees valuations $\operatorname{RV}(I)$ from the bounded facets of $\operatorname{NP}(I)$.
- `newtonPolyhedron(I)` — constructs $\operatorname{NP}(I)$ as a `Polyhedra` `Polyhedron`.
- `jumpingNumbers(I, b)` / `jumpingNumbers(I, a, b)` — jumping exponents of $r \mapsto \overline{I_r}$ for monomial ideals.

### Rational Symbolic and Saturated Powers
- `rationalSymbolicPower(I, u)` / `rationalSymbolicPower(I, p, e)` — computes $\overline{I_{(u)}}$ (`Strategy => "Polyhedral"` via the symbolic region $\Sigma(I)$, `Strategy => "Saturation"` via $\operatorname{sat}_{K_u}(\overline{I_u})$, or `Strategy => "PrimaryDecomposition"`).
- `rationalSaturatedPower(I, K, u)` — computes $\operatorname{sat}_K(\overline{I_u}) = \overline{I_u} : K^\infty$.
- `isInRationalSymbolicPower(f, I, u)` — tests membership $f \in \overline{I_{(u)}}$.
- `rationalSymbolicPowerFiltration` — fixed-denominator `(I, e, maxNum)` or monomial jumping filtration `(I, a, b)`.
- `monomialSymbolicReesValuations(I)` — extracts $\operatorname{RV}_a(I) = \{v \in \operatorname{RV}(I) \mid c(v) \subseteq \mathfrak{p} \text{ for some } \mathfrak{p} \in \operatorname{Ass}(I)\}$.
- `symbolicRegion(I)` — constructs $\Sigma(I)$ as a `Polyhedra` `Polyhedron`.
- `symbolicJumpingNumbers(I, b)` / `symbolicJumpingNumbers(I, a, b)` — jumping exponents of $r \mapsto \overline{I_{(r)}}$ for monomial ideals.

## Installation & Quick Start

### Option 1: Clone and load directly
```bash
git clone https://github.com/dipendranathmahato/RationalPowers.git
cd RationalPowers
M2
```

Inside Macaulay2:
```m2
path = prepend("./", path)
loadPackage "RationalPowers"

R = QQ[x, y, z]
I = ideal(x*y, y*z, z*x)
rationalPower(I, 2)
rationalSymbolicPower(I, 2)
symbolicRegion I
symbolicJumpingNumbers(I, 2)
```

### Option 2: Install permanently in Macaulay2
From the cloned repository folder, run inside Macaulay2:
```m2
path = prepend("./", path)
installPackage "RationalPowers"
```
Afterward, `loadPackage "RationalPowers"` and `help "RationalPowers"` work from any directory.

### Option 3: Download the single package file
```bash
curl -LO https://raw.githubusercontent.com/dipendranathmahato/RationalPowers/main/RationalPowers.m2
```

### Run Tests & Examples
```m2
path = prepend("./", path)
check "RationalPowers"
```

```bash
M2 --script examples.m2
```

## Documentation Manuscript

- LaTeX source: `manuscript.tex`
- Compiled PDF: `manuscript.pdf`
