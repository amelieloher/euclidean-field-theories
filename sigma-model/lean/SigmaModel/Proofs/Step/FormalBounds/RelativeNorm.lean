module

public import SigmaModel.Proofs.Step.FormalBounds.Fields
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport

/-!
# Displacement estimates for the old polynomials (L1063–L1072, L1917, L1962)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem offset_distance (T : Periods G) (o : G) (r : Site 0 0) :
    T.dist o (o + T.proj (toLattice r)) ≤ euclNorm (toLattice r) :=
  ObsEnergy.dist_le T (by simp)

theorem relative_bound (I : FormalInput G G') {a K D : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hspin : LocalVector I a id I.fineSpin K D)
    (Y : G') (o : G) (r : Site 0 0) :
    VectorNormLe (I.relative o r) (anchorWeight I.grid I.fine I.coarse a Y)
      ((K + 512 * K ^ 3) * locationFactor I a (3 * D) Y o *
        Real.exp (a * D * euclNorm (toLattice r))) := by
  let x := o + I.fine.proj (toLattice r)
  let L := locationFactor I a D Y o
  let E := Real.exp (a * D * euclNorm (toLattice r))
  have hL : 1 ≤ L := Real.one_le_exp (mul_nonneg (mul_nonneg ha hD) (dist_nonneg I.fine _ _))
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hs := locationFactor_shift I ha hD Y o x
  have hv : VectorNormLe (I.fineSpin x) (anchorWeight I.grid I.fine I.coarse a Y)
      (K * L * E) := by
    apply vec_mono (hspin Y x)
    calc
      _ ≤ K * (L * Real.exp (a * D * I.fine.dist o x)) :=
        mul_le_mul_of_nonneg_left hs hK
      _ ≤ _ := by
        rw [mul_assoc K L E]
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hL)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (offset_distance I.fine o r) (mul_nonneg ha hD))
  have ht := vec_tang (anchorWeight_one_le I.grid I.fine I.coarse ha Y) (hspin Y o) hv
  apply vec_mono ht
  have he : locationFactor I a (3 * D) Y o = L ^ 3 := by
    rw [show 3 * D = D + D + D by ring, locationFactor_add, locationFactor_add]
    ring
  rw [he]
  change K * L * E + 8 * ((64 * (K * L * (K * L * E))) * (K * L)) ≤
    (K + 512 * K ^ 3) * L ^ 3 * E
  have hpow : L ≤ L ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 3)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK) hE
  nlinarith only [h1]

theorem relative_dot_bound (I : FormalInput G G') {a K D : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hspin : LocalVector I a id I.fineSpin K D)
    (Y : G') (o : G) (r s : Site 0 0) :
    TruncatedNormLe (formalDot (I.relative o r) (I.relative o s))
      (anchorWeight I.grid I.fine I.coarse a Y)
      (64 * (K + 512 * K ^ 3) ^ 2 * locationFactor I a (6 * D) Y o *
        Real.exp (a * D * (euclNorm (toLattice r) + euclNorm (toLattice s)))) := by
  have h := trunc_dot (anchorWeight_one_le I.grid I.fine I.coarse ha Y)
    (relative_bound I ha hK hD hspin Y o r) (relative_bound I ha hK hD hspin Y o s)
  convert h using 1
  rw [show 6 * D = 3 * D + 3 * D by ring, locationFactor_add, mul_add, Real.exp_add]
  ring

theorem trunc_product {X X' : Type} {ι : Type*} {ω : Leg X X' → ℝ}
    {F : ι → Formal X X'} {b : ι → ℝ} (hω : ∀ a, 0 ≤ ω a)
    (S : Finset ι) (hF : ∀ i ∈ S, TruncatedNormLe (F i) ω (b i)) :
    TruncatedNormLe (∏ i ∈ S, F i) ω (8 ^ S.card * ∏ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using trunc_one hω
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ, Finset.prod_insert hx]
    convert trunc_mul (hF x (Finset.mem_insert_self _ _)) (ih fun i hi =>
      hF i (Finset.mem_insert_of_mem hi)) using 1
    ring

end SigmaModel.FormalBoundsEstimates
