-- Examples demonstrating the RationalPowers package
-- (Rational powers and rational symbolic powers of ideals)
-- Run from this directory:
--   M2 --script examples.m2

path = prepend("./", path)
loadPackage("RationalPowers", Reload => true)

print "=== 1. Monomial Ideals, Rees Valuations, and Jumping Numbers ==="
R = QQ[x, y]
I = ideal(x^2, y^3)
print("I = ", I)
print("I_(1/2) = ", rationalPower(I, 1/2))
print("I_(2/3) = ", rationalPower(I, 2/3))
print("I_(5/6) = ", rationalPower(I, 5/6))
print("RV(I) = ", monomialReesValuations I)
print("Jumping numbers of I in (0, 1]: ", jumpingNumbers(I, 1))
print("Is y in I_(1/3)? ", isInRationalPower(y, I, 1/3))
print("Is y in I_(1/2)? ", isInRationalPower(y, I, 1/2))

print "\n=== 2. Rational Symbolic Powers (Dey-Ha-Mahato-Mantero) ==="
-- Example 2.5 and Theorem 2.12: I = (xy, yz, zx)
R3 = QQ[x, y, z]
I25 = ideal(x*y, y*z, z*x)
print("Example 2.5: I_2 = ", rationalPower(I25, 2))
print("Example 2.5: I_(2) = ", rationalSymbolicPower(I25, 2))
print("Theorem 2.12: I_(3/2) == I_(2)? ", rationalSymbolicPower(I25, 3/2) == rationalSymbolicPower(I25, 2))
print("RV(I) = ", monomialReesValuations I25)
print("RV_a(I) = ", monomialSymbolicReesValuations I25)
print("jumpingNumbers(I, 2) = ", jumpingNumbers(I25, 2))
print("symbolicJumpingNumbers(I, 2) = ", symbolicJumpingNumbers(I25, 2))
print("vertices NP(I) = ", vertices newtonPolyhedron I25)
print("vertices Sigma(I) = ", vertices symbolicRegion I25)
print("sat_{(x,y,z)}(I_2) = ", rationalSaturatedPower(I25, ideal(x, y, z), 2))
print("xyz in I_2? ", isInRationalPower(x*y*z, I25, 2),
      "; xyz in I_(2)? ", isInRationalSymbolicPower(x*y*z, I25, 2))

-- Example 2.8 (r = 0): strict containment \overline{I^(1)} \subsetneq \overline{I_(1)}
I0 = ideal(x^3, y^3, x^2*y, x^2*z - x*y^2)
print("Example 2.8: integralClosure(I[0]) = ", integralClosure I0)
print("Example 2.8: I[0]_(1) = ", rationalSymbolicPower(I0, 1))
print("Example 2.8: I[0]_(1/2) (rational) = ", rationalPower(I0, 1/2))
print("Example 2.8: I[0]_(1/2) (symbolic) = ", rationalSymbolicPower(I0, 1/2))

print "\n=== 3. Non-Monomial Ideals and Singular Quotient Rings ==="
J = ideal(x^2 - y^3, x*y)
print("J_(1/2) = ", rationalPower(J, 1/2))
print("Filtration J_(m/2), m = 1..3:")
scan(rationalPowerFiltration(J, 2, 3), pr -> print("  u = ", pr#0, " => ", pr#1))

S1 = QQ[x, y, z] / ideal(x*y - z^2)
print("In QQ[x,y,z]/(xy - z^2), (x)_(1/2) = ", rationalPower(ideal(x), 1/2))
print("In QQ[x,y,z]/(xy - z^2), (x)_((1/2)) = ", rationalSymbolicPower(ideal(x), 1/2))

S2 = QQ[x, y] / ideal(y^2 - x^3)
print("In QQ[x,y]/(y^2 - x^3), (x)_(1/2) = ", rationalPower(ideal(x), 1/2))
print("In QQ[x,y]/(y^2 - x^3), (x)_(3/2) = ", rationalPower(ideal(x), 3/2))

print "\n=== 4. Normalized Rational Rees Algebra ==="
Bbar = rationalReesAlgebra(I, 2)
print("Multidegrees of generators of Bbar(I, 2): ", degrees Bbar)
