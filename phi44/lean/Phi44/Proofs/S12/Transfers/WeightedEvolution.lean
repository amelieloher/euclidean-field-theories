module

public import Phi44.Proofs.S12.Transfers.OperatorBounds
public import Phi44.Proofs.S12.Transfers.Between
public import Phi44.Proofs.S12.Transfers.WeightedLink

/-!
# Weighted products in the observation chain

Apply the expansion of Proposition 12.3, paper lines 4080–4090,
to the actual conditional row operators.
-/

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Phi44.Proofs.Transfers

/-- The properties of the backward laws used by the row operators. -/
public structure BackwardKernels (Ch : ObservationChain) : Prop where
  measurable : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi)
  marginal : ∀ i (hi : i ≤ Ch.M), (Ch.extLaw (i + 1)).bind (Ch.stepLaw i hi) = Ch.extLaw i
  dominated : ∀ i (hi : i ≤ Ch.M) z, IsProbabilityMeasure (Ch.stepLaw i hi z) ∧
    ∃ B : ℝ≥0∞, B < ∞ ∧ Ch.stepLaw i hi z ≤ B • Ch.extLaw i

/-- The regularity of an edge kernel required for conditional integration. -/
public structure BoundedLink (Ch : ObservationChain) (J : Ch.LinkFamily) : Prop where
  measurable : ∀ i ≤ Ch.M, ∀ u v,
    Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v)
  bounded : ∀ i ≤ Ch.M, ∃ B : ℝ, 0 ≤ B ∧ ∀ z x u v, |J i z x u v| ≤ B

variable (Ch : ObservationChain) (R : BackwardKernels Ch)
variable (J : Ch.LinkFamily) (LJ : BoundedLink Ch J)

private noncomputable def operatorAt (i : ℕ) :
    rowSpace Ch i →+ rowSpace Ch (i + 1) :=
  if hi : i ≤ Ch.M then
    rowOperator Ch J i hi (R.measurable i hi) (R.marginal i hi) (R.dominated i hi)
      (LJ.measurable i hi) ((LJ.bounded i hi).choose)
      ((LJ.bounded i hi).choose_spec.1) ((LJ.bounded i hi).choose_spec.2)
  else 0

private theorem operatorAt_apply (i : ℕ) (hi : i ≤ Ch.M) (F : rowSpace Ch i) :
    (operatorAt Ch R J LJ i F).val =
      fun z y => (↑(Ch.extEll i / Ch.extEll (i + 1)) : ℂ) * rowStep Ch J i hi F.val z y := by
  simp only [operatorAt, dite_eq_left hi, rowOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

private theorem evolve_eq (e p q : ℕ) (h : p ≤ q) (hq : e + q ≤ Ch.M + 1)
    (F : rowSpace Ch (e + p)) :
    (evolve (E := fun i => rowSpace Ch (e + i)) (fun k => operatorAt Ch R J LJ (e + k)) p q h F).val =
      rowBetween Ch J (e + p) (e + q) (by omega) hq F.val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    change (evolve (fun k => operatorAt Ch R J LJ (e + k)) p p le_rfl F).val =
      rowBetween Ch J (e + p) (e + p) le_rfl _ F.val
    rw [evolve_refl, AddMonoidHom.id_apply, rowBetween_same]
  | succ d ih =>
    change (evolve (fun k => operatorAt Ch R J LJ (e + k)) p (p + d + 1) (by omega) F).val =
      rowBetween Ch J (e + p) (e + (p + d) + 1) (by omega) hq F.val
    rw [evolve_succ _ p (p + d) (by omega), AddMonoidHom.comp_apply,
      operatorAt_apply Ch R J LJ (e + (p + d)) (by omega), ih (by omega) (by omega)]
    funext z y
    exact (rowBetween_succ Ch J (e + p) (e + (p + d)) (by omega) hq F.val z y).symm

private theorem vectorSq_cast {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (V : TorusSite N' → ℂ) :
    vectorSq (fun y : TorusSite N => V (castSite h y)) = vectorSq V := by
  subst N'
  rfl

private theorem norm_between {K : ℝ} (hK : 0 ≤ K)
    (hU : ∀ p d (h : p + d ≤ Ch.M + 1)
      (F : TorusField (Ch.extSide p) → TorusSite (Ch.extSide p) → ℂ),
      (∀ u, MemLp (fun x => F x u) 2 (Ch.extLaw p)) →
      ∀ φ : TorusField (Ch.extSide (p + d)),
        vectorSq (Ch.linkUp J p d h (fun x (_ : Unit) => F x) φ ()) ≤
          ENNReal.ofReal (K * (Ch.extEll (p + d) / Ch.extEll p) ^ 2) *
            Ch.condSqUp p d h (fun x => vectorSq (F x)) φ)
    (p q : ℕ) (h : p ≤ q) (hq : q ≤ Ch.M + 1) (F : rowSpace Ch p)
    (z : TorusField (Ch.extSide q)) :
    vectorRoot (rowBetween Ch J p q h hq F.val z) ≤
      ENNReal.ofReal (Real.sqrt K) * (condBetween Ch p q h hq (fun x => vectorSq (F.val x)) z) ^ (1 / 2 : ℝ) := by
  let s := Ch.extEll p / Ch.extEll q
  have hs : 0 < s := div_pos (extEll_pos Ch _) (extEll_pos Ch _)
  let he := congrArg Ch.extSide (Nat.add_sub_of_le h).symm
  let φ := castField he z
  have hb : ∀ y, rowBetween Ch J p q h hq F.val z y =
      (s : ℂ) * Ch.linkUp J p (q - p) (by omega) (fun x (_ : Unit) => F.val x) φ () (castSite he y) := fun _ => rfl
  have heq : Ch.extEll (p + (q - p)) / Ch.extEll p = s⁻¹ := by
    change _ = (Ch.extEll p / Ch.extEll q)⁻¹
    rw [Nat.add_sub_of_le h, inv_div]
  have hu := hU p (q - p) (by omega) F.val (fun u => (F.property u).2) φ
  rw [heq] at hu
  unfold vectorRoot
  have hsquare : vectorSq (rowBetween Ch J p q h hq F.val z) ≤
      ENNReal.ofReal K * condBetween Ch p q h hq (fun x => vectorSq (F.val x)) z := by
    rw [funext hb]
    rw [vectorSq_const_mul _ hs.le, vectorSq_cast he]
    refine (mul_le_mul_right hu _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    field_simp [hs.ne']
  refine (ENNReal.rpow_le_rpow hsquare (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_rpow_of_nonneg hK (show (0 : ℝ) ≤ 1 / 2 by norm_num)

private theorem scale_increase (i : ℕ) :
    Ch.extEll i ≤ Ch.extEll (i + 1) := by
  have hb : (1 : ℝ) ≤ Ch.b := by exact_mod_cast Ch.b_pos
  cases i with
  | zero => rfl
  | succ i =>
    change (Ch.b : ℝ) ^ i ≤ (Ch.b : ℝ) ^ (i + 1)
    exact pow_le_pow_right₀ hb (Nat.le_succ _)

private theorem scale_geom (hb : 2 ≤ Ch.b) (e n : ℕ) :
    (∑ i ∈ range n, Ch.extEll (e + i)) ≤ 2 * Ch.extEll (e + n) := by
  induction n with
  | zero => simp only [range_zero, sum_empty]; exact mul_nonneg (by norm_num) (extEll_pos Ch _).le
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : e + n = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
      norm_num [ObservationChain.extEll]
    have hb' : (2 : ℝ) ≤ Ch.b := by exact_mod_cast hb
    have hh : Ch.extEll (e + (n + 1)) = (Ch.b : ℝ) * Ch.extEll (e + n) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [← Nat.add_assoc, hk]
      change (Ch.b : ℝ) ^ (k + 1) = (Ch.b : ℝ) * (Ch.b : ℝ) ^ k
      rw [pow_succ, mul_comm]
    rw [hh]
    have h₃ : (3 : ℝ) ≤ 2 * Ch.b := by linarith
    calc
      _ ≤ 2 * Ch.extEll (e + n) + Ch.extEll (e + n) := add_le_add_left ih _
      _ = 3 * Ch.extEll (e + n) := by ring
      _ ≤ (2 * Ch.b) * Ch.extEll (e + n) := mul_le_mul_of_nonneg_right h₃ (extEll_pos Ch _).le
      _ = _ := mul_assoc _ _ _

include R LJ in
/-- Assemble the weighted estimate from the unweighted estimates and the
small error on each link. The constants are uniform in the depth. -/
public theorem weighted_rows (W : Ch.LinkFamily) (LW : BoundedLink Ch W)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hb : 2 ≤ Ch.b)
    (hU : ∀ p d (h : p + d ≤ Ch.M + 1)
      (F : TorusField (Ch.extSide p) → TorusSite (Ch.extSide p) → ℂ),
      (∀ u, MemLp (fun x => F x u) 2 (Ch.extLaw p)) →
      ∀ φ : TorusField (Ch.extSide (p + d)),
        vectorSq (Ch.linkUp J p d h (fun x (_ : Unit) => F x) φ ()) ≤
          ENNReal.ofReal (K * (Ch.extEll (p + d) / Ch.extEll p) ^ 2) *
            Ch.condSqUp p d h (fun x => vectorSq (F x)) φ)
    (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    (hE : ∀ i < e + d, ∀ z x v,
      vectorSq (act (W i z x - J i z x)ᵀ v) ≤
        ENNReal.ofReal ((L * (Ch.extEll i / Ch.extEll (e + d))) ^ 2) * vectorSq v)
    (F : rowSpace Ch e) (z : TorusField (Ch.extSide (e + d))) :
    vectorSq (Ch.linkUp W e d h (fun x (_ : Unit) => F.val x) z ()) ≤
      ENNReal.ofReal ((Real.sqrt K * Real.exp (2 * Real.sqrt K * L)) ^ 2 *
        (Ch.extEll (e + d) / Ch.extEll e) ^ 2) *
          Ch.condSqUp e d h (fun x => vectorSq (F.val x)) z := by
  let A := Real.sqrt K
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  let δ (i : ℕ) := L * (Ch.extEll (e + i) / Ch.extEll (e + d))
  have hδ (i : ℕ) : 0 ≤ δ i := mul_nonneg hL (div_nonneg (extEll_pos Ch _).le (extEll_pos Ch _).le)
  let E (i : ℕ) := rowSpace Ch (e + i)
  let Z (i : ℕ) := TorusField (Ch.extSide (e + i))
  let ρ (i : ℕ) (f : E i) (x : Z i) := vectorRoot (f.val x)
  let U (i : ℕ) : E i →+ E (i + 1) := operatorAt Ch R J LJ (e + i)
  let V (i : ℕ) : E i →+ E (i + 1) := operatorAt Ch R W LW (e + i)
  let S (p q : ℕ) (hp : p ≤ q) (f : Z p → ℝ≥0∞) (x : Z q) :=
    if hq : e + q ≤ Ch.M + 1 then condBetween Ch (e + p) (e + q) (by omega) hq f x else 0
  have hMono (p q : ℕ) (hp : p ≤ q) : Monotone (S p q hp) := by
    intro f g hfg x
    by_cases hq : e + q ≤ Ch.M + 1
    · simpa only [S, dite_eq_left hq] using (condBetween_mono Ch (e + p) (e + q) (by omega) hq) hfg x
    · simp [S, hq]
  have hConst (p q : ℕ) (hp : p ≤ q) (c : ℝ≥0∞) (hc : c ≠ ∞) f x :
      S p q hp (fun x => c * f x) x = c * S p q hp f x := by
    by_cases hq : e + q ≤ Ch.M + 1
    · simpa only [S, dite_eq_left hq] using condBetween_mul Ch (e + p) (e + q) (by omega) hq c hc f x
    · simp [S, hq]
  have hComp (p q r : ℕ) (hp : p ≤ q) (hq : q ≤ r) (hr : r ≤ d) f x :
      S q r hq (S p q hp f) x = S p r (hp.trans hq) f x := by
    have hr' : e + r ≤ Ch.M + 1 := by omega
    have hq' : e + q ≤ Ch.M + 1 := by omega
    simp only [S, dite_eq_left hr', dite_eq_left hq']
    exact condBetween_comp Ch (e + p) (e + q) (e + r) (by omega) (by omega) hr' f x
  have hPlain (p q : ℕ) (hp : p ≤ q) (hq : q ≤ d) (f : E p) (x : Z q) :
      ρ q (evolve U p q hp f) x ≤ ENNReal.ofReal A *
        (S p q hp (fun y => ρ p f y ^ 2) x) ^ (1 / 2 : ℝ) := by
    have hq' : e + q ≤ Ch.M + 1 := by omega
    dsimp only [ρ, U]
    rw [evolve_eq Ch R J LJ e p q hp hq']
    simp only [S, dite_eq_left hq', vectorRoot_sq]
    exact norm_between Ch J hK hU (e + p) (e + q) (by omega) hq' f x
  have hDiff (i : ℕ) (hi : i + 1 ≤ d) (f : E i) (x : Z (i + 1)) :
      ρ (i + 1) ((V i - U i) f) x ^ 2 ≤ ENNReal.ofReal (δ i ^ 2) *
        S i (i + 1) (by omega) (fun y => ρ i f y ^ 2) x := by
    have hi' : e + i ≤ Ch.M := by omega
    have hi'' : e + (i + 1) ≤ Ch.M + 1 := by omega
    let s := Ch.extEll (e + i) / Ch.extEll (e + i + 1)
    have hs : 0 ≤ s := (div_pos (extEll_pos Ch _) (extEll_pos Ch _)).le
    have hs' : s ≤ 1 := (div_le_one (extEll_pos Ch _)).mpr (scale_increase Ch _)
    have hsplit : s ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hs hs' 2
    have heq :
        (((V i - U i) f).val x) =
          fun y => (s : ℂ) * (rowStep Ch W (e + i) hi' f.val x - rowStep Ch J (e + i) hi' f.val x) y := by
      funext y
      change ((V i f).val x y - (U i f).val x y) = _
      simp only [V, U, operatorAt_apply Ch R W LW (e + i) hi', operatorAt_apply Ch R J LJ (e + i) hi',
        Pi.sub_apply, mul_sub, s]
    simp only [ρ, vectorRoot_sq, heq, S, dite_eq_left hi'']
    rw [vectorSq_const_mul (rowStep Ch W (e + i) hi' f.val x -
      rowStep Ch J (e + i) hi' f.val x) hs]
    change _ ≤ ENNReal.ofReal (δ i ^ 2) * condBetween Ch (e + i) (e + i + 1) _ hi'' _ x
    rw [condBetween_succ Ch (e + i) (e + i) le_rfl hi'']
    simp only [condBetween_same]
    have hj := rowStep_sub_sq Ch J W (e + i) hi' (R.dominated _ hi') (LJ.measurable _ hi')
      (LW.measurable _ hi') _ _ (LJ.bounded _ hi').choose_spec.2 (LW.bounded _ hi').choose_spec.2
      f x (fun y v => hE (e + i) (by omega) x y v)
    refine (mul_le_mul_right hj _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (mul_le_of_le_one_left'
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsplit)) _
  have hBound := weighted_evolution ρ (fun _ _ => vectorRoot_zero)
    (fun _ _ _ _ => vectorRoot_add _ _) S hMono hConst d hComp U V F hA δ hδ hPlain hDiff z
  have he : (∑ i ∈ range d, A * δ i) ≤ 2 * A * L := by
    have ht := scale_geom Ch hb e d
    calc
      _ = A * L * ((∑ i ∈ range d, Ch.extEll (e + i)) / Ch.extEll (e + d)) := by
        simp_rw [δ, ← mul_assoc, ← Finset.mul_sum, Finset.sum_div]
      _ ≤ A * L * 2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (extEll_pos Ch _)).mpr ht) (mul_nonneg hA hL)
      _ = _ := by ring
  have hBound' := hBound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hA)) _)
  simp only [ρ, V, evolve_eq Ch R W LW e 0 d (Nat.zero_le _) h, Nat.add_zero, S, dite_eq_left h,
    condBetween_lag, vectorRoot_sq] at hBound'
  have heq : rowBetween Ch W e (e + d) (Nat.le_add_right e d) h F.val z =
      fun y => (↑(Ch.extEll e / Ch.extEll (e + d)) : ℂ) *
        Ch.linkUp W e d h (fun x (_ : Unit) => F.val x) z () y :=
    funext (rowBetween_lag Ch W e d h F.val z)
  have hs : 0 < Ch.extEll e / Ch.extEll (e + d) := div_pos (extEll_pos Ch _) (extEll_pos Ch _)
  have hsq := pow_le_pow_left' hBound' 2
  rw [vectorRoot_sq, mul_pow, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_ofNat,
    ← ENNReal.rpow_mul] at hsq
  norm_num only [one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hsq
  rw [heq, vectorSq_const_mul _ hs.le] at hsq
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal
    ((Ch.extEll e / Ch.extEll (e + d)) ^ 2) ≠ 0) ENNReal.ofReal_ne_top).mp
  refine hsq.trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 2
  dsimp only [A]
  field_simp [(extEll_pos Ch e).ne', (extEll_pos Ch (e + d)).ne']

end Phi44.Proofs.Transfers
