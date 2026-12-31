module

public import SigmaModel.Proofs.Spin.Linear.Row
public import SigmaModel.Proofs.Spin.Source.VarianceTail
public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Proofs.Tools.Chain.Scales
public import SigmaModel.Statements.Spin.Assembly

/-!
# Unnormalized means of prediction rows
L3635–L3637 and L3642 for SpinMeanLinearComparison.
-/

public section

namespace SigmaModel.SpinMeanLinear

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- The restored row also has a second absolute distance moment. -/
theorem sharp_second_moment {S : Finset Lattice} (o : S) {a r B : ℝ}
    {p : Lattice → ℝ} (ha : 0 < a) (hp : StarLe a o.1 p B) :
    ∑ y : S, |spinSharp o r p y| * euclNorm (y.1-o.1)^2 ≤ B := by
  classical
  calc
    _ ≤ ∑ y : S, (1+euclNorm (y.1-o.1))^3 *
        Real.exp (a*euclNorm (y.1-o.1)) * |p y.1| := by
      apply Finset.sum_le_sum
      intro y _
      have hd := ObsTorus.euclNorm_nonneg (y.1-o.1)
      by_cases hy : y = o
      · subst y
        simp [euclNorm]
      · have hcoef : |spinSharp o r p y| ≤ |p y.1| := by
          simp only [spinSharp, hy, ite_false, add_zero]
          split <;> simp
        have hp : euclNorm (y.1-o.1)^2 ≤ (1+euclNorm (y.1-o.1))^3 := by
          nlinarith [mul_nonneg hd (sq_nonneg (euclNorm (y.1-o.1)))]
        have he := Real.one_le_exp (mul_nonneg ha.le hd)
        calc
          _ ≤ |p y.1| * euclNorm (y.1-o.1)^2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          _ ≤ _ := by
            rw [mul_comm |p y.1|]
            exact mul_le_mul_of_nonneg_right (hp.trans
              (le_mul_of_one_le_right (by positivity) he)) (abs_nonneg _)
    _ ≤ B := by
      let w (x : Lattice) := (1+euclNorm (x-o.1))^3 *
        Real.exp (a*euclNorm (x-o.1)) * |p x|
      change (∑ y : S, w y.1) ≤ B
      rw [← Finset.sum_subtype S (fun _ => Iff.rfl) w]
      exact hp S

/-- A row of mass one applied to unit vectors: the longitudinal mean defect
is minus half the row average of squared chords. -/
theorem row_axis_identity {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r : I → ℝ) (hr : ∑ i, r i = 1)
    (f : I → E) (e : E) (hf : ∀ i, ‖f i‖ = 1) (he : ‖e‖ = 1) :
    inner ℝ (∑ i, r i • f i) e - 1 = ∑ i, (-r i/2) * ‖f i-e‖^2 := by
  rw [sum_inner]
  simp_rw [inner_smul_left, RCLike.conj_to_real]
  conv_lhs => rw [← hr, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := norm_sub_sq_real (f i) e
  rw [hf,he,one_pow] at h
  rw [h]
  ring

/-- First and second moments of the chord give the length estimate for a
signed, mass-one row with controlled distance moments. -/
theorem row_moments {Ω I E : Type} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p)
    (r d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (B W g : ℝ)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hg : 0 ≤ g)
    (hr : ∑ i, r i = 1) (hr₁ : ∑ i, |r i| * d i ≤ B)
    (hr₂ : ∑ i, |r i| * d i^2 ≤ B)
    (f : I → Ω → E) (e : Ω → E)
    (hf : ∀ i, StronglyMeasurable (f i))
    (hunit : ∀ i q, ‖f i q‖ = 1) (heunit : ∀ q, ‖e q‖ = 1)
    (hch : ∀ i, SpinLpLe μ (2*(2*p)) (f i-e) (W*g*d i)) :
    let v := fun q => ∑ i, r i • f i q
    SpinLpLe μ (2*p) (v-e) (B*W*g) ∧
      SpinLpLe μ (2*p) (fun q => ‖v q‖-1) ((B*W^2+(B*W)^2)*g^2) := by
  classical
  intro v
  have hq : 1 ≤ 2*p := one_le_two.trans (by
    simpa using mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ≥0) ≤ 2))
  have hq' : 1 ≤ 2*(2*p) := one_le_two.trans (by
    simpa using mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ≥0) ≤ 2))
  have hv : StronglyMeasurable v := by
    have h := Finset.stronglyMeasurable_sum Finset.univ fun i _ => (hf i).const_smul (r i)
    convert h using 1
    funext q
    simp [v,Finset.sum_apply,Pi.smul_apply]
  have hv₀ : v-e = ∑ i, r i • (f i-e) := by
    funext q
    simp only [v,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_smul,hr,one_smul]
  have hfull : SpinLpLe μ (2*(2*p)) (v-e) (B*W*g) := by
    rw [hv₀]
    have h := SpinLpLe.sum hq' Finset.univ _ _ (fun i _ => (hch i).smul (r i))
      (fun i _ => by have := hd i; positivity)
    apply h.mono
    calc
      _ = (∑ i, |r i| *d i)*(W*g) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ B*W*g := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hr₁ (mul_nonneg hW hg)
  have hfull' : SpinLpLe μ (2*p) (v-e) (B*W*g) :=
    ⟨hfull.1, (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast
      (le_mul_of_one_le_left (by positivity : 0 ≤ 2*p)
        (by norm_num : (1 : ℝ≥0) ≤ 2)))).trans hfull.2⟩
  refine ⟨hfull', ?_⟩
  have hpar : SpinLpLe μ (2*p) (fun q => inner ℝ (v q) (e q)-1) (B*W^2*g^2/2) := by
    have eq : (fun q => inner ℝ (v q) (e q)-1) =
        ∑ i, (-r i/2) • (fun q => ‖(f i-e) q‖^2) := by
      funext q
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      exact row_axis_identity r hr (fun i => f i q) (e q) (fun i => hunit i q) (heunit q)
    rw [eq]
    have h := SpinLpLe.sum hq Finset.univ _ _ (fun i _ =>
      ((hch i).norm_sq (by have := hd i; positivity)).smul (-r i/2))
      (fun i _ => by positivity)
    apply h.mono
    calc
      _ = (∑ i, |r i| *d i^2)*(W^2*g^2/2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0 : ℝ)<2)]
        ring
      _ ≤ B*W^2*g^2/2 := by
        convert mul_le_mul_of_nonneg_right hr₂ (by positivity : 0 ≤ W^2*g^2/2) using 1
        ring
  have h := spin_mean_length_moment μ (2*p) hq v e hv heunit (B*W*g) (B*W^2*g^2/2)
    (by positivity) (by positivity) hfull hpar
  exact h.mono (by ring_nf; exact le_rfl)

/-- The full folded row differs from its sharp version by the planar tail.
The fold may identify any of the lattice labels. -/
theorem folded_row_tail {G E : Type} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : Periods G) {o : Lattice} {r : ℕ} (o' : spinWindow o r) (ho : o'.1 = o)
    (p : Lattice → ℝ) {a B : ℝ} (ha : 0 < a) (hp : StarLe a o p B)
    (f : G → E) (hf : ∀ y, ‖f y‖ ≤ 1) :
    ‖(∑ y, (∑' z : {z : Lattice // T.proj z = y}, p z.1) • f y) -
      ∑ y : spinWindow o r, spinSharp o' r p y • f (T.proj y.1)‖ ≤
        2*B*Real.exp (-a*((r : ℝ)/10)) := by
  classical
  let S := (spinWindow o r).filter (fun y => euclNorm (y-o'.1) ≤ (r : ℝ)/10)
  obtain ⟨hs,ht⟩ := SpinSource.star_tail ha o p hp S (SpinSource.sharp_omitted_distance o' ho)
  have h := SpinSource.mass_restored_tail p hs S o'.1 (f ∘ T.proj) 1 zero_le_one
    (fun _ => hf _)
  rw [← SpinSource.sharp_sum_restored o' r p (f ∘ T.proj)] at h
  have hfold := BondTerms.fold_action (fun (_ : Unit) => ()) T.proj
    (A := fun (_ : Unit) z => p z) (a := ∑' x, |p x|)
    (fun _ => ⟨by simpa [Real.norm_eq_abs] using hs,by simp [Real.norm_eq_abs]⟩) f
    zero_le_one hf ()
  have he : (∑ y, (∑' z : {z : Lattice // T.proj z = y}, p z.1) • f y) =
      ∑' y, p y • f (T.proj y) := by
    simpa [BondTerms.action,foldKernel,tsum_fintype,Function.comp_def] using hfold
  rw [he]
  exact h.trans (by nlinarith)

end

end SigmaModel.SpinMeanLinear

