module

public import SigmaModel.Proofs.Pin.Growth.Moments

/-! The second square comparison, L4633–L4641 and L4674–L4679. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PinGrowthProof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}

private theorem lp_add_real {f h : Ω → ℝ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal a)
    (hh : eLpNorm h (ENNReal.ofReal p) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun q => f q + h q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (a+b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le (f := f) (g := h) (ENNReal.one_le_ofReal.mpr hp)).trans
    (add_le_add hf hh)

private theorem lp_scale_real {f : Ω → ℝ} {a c : ℝ} (hc : 0 ≤ c)
    (hf : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal a) :
    eLpNorm (fun q => c * f q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (c*a) := by
  change eLpNorm (c • f) _ _ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hc, ENNReal.ofReal_mul hc]
  gcongr

private theorem lp_product_real {f h : Ω → ℝ} (hp : 0 < p)
    {a b : ℝ} (ha : 0 ≤ a)
    (hf : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal a)
    (hh : eLpNorm h (ENNReal.ofReal p) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun q => f q * h q) (ENNReal.ofReal (p/2)) μ ≤ ENNReal.ofReal (a*b) := by
  let : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p)
      (ENNReal.ofReal (p/2)) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < p/2),
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hp.le)]
    congr 1
    field_simp
    ring
  change eLpNorm (f • h) _ _ ≤ _
  rw [ENNReal.ofReal_mul ha]
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal p)
    (φ := f) (f := h) (by positivity : 0 < ENNReal.ofReal (p/2))).trans
      (mul_le_mul hf hh (by positivity) (by positivity))

/-- From two scalar linear majorants and a square majorant one obtains both
error moments. The intermediate transport needs only its pointwise bounds. -/
theorem square_errors {E : Type*} [NormedAddCommGroup E]
    (hp : 2 ≤ p) (A H F : Ω → E) (Q : Ω → ℝ)
    (v u w : Ω → ℝ) {b c d e : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hmA : AEStronglyMeasurable A μ) (hmF : AEStronglyMeasurable F μ)
    (hmQ : AEStronglyMeasurable Q μ)
    (hF : eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal b)
    (hv : eLpNorm v (ENNReal.ofReal p) μ ≤ ENNReal.ofReal c)
    (hu : eLpNorm u (ENNReal.ofReal p) μ ≤ ENNReal.ofReal d)
    (hw : eLpNorm w (ENNReal.ofReal (p/2)) μ ≤ ENNReal.ofReal e)
    (h₁ : ∀ q, ‖H q - F q‖ ≤ v q) (h₂ : ∀ q, ‖A q - H q‖ ≤ u q)
    (h₃ : ∀ q, |‖H q‖^2 - Q q| ≤ w q) :
    eLpNorm (fun q => A q - F q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (c+d) ∧
    eLpNorm (fun q => ‖A q‖^2 - Q q) (ENNReal.ofReal (p/2)) μ ≤
      ENNReal.ofReal (d * (2*(b+c+d)+d) + e) := by
  have hlin : ∀ q, ‖A q - F q‖ ≤ v q + u q := by
    intro q
    rw [show A q - F q = (H q - F q) + (A q - H q) by abel]
    exact (norm_add_le _ _).trans (add_le_add (h₁ q) (h₂ q))
  have hE := (eLpNorm_mono_real (hmA.sub hmF) hlin).trans
    (lp_add_real (by linarith) hc hd hv hu)
  have hAn : eLpNorm A (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (b+c+d) := by
    have hEq : A = fun q => F q + (A q - F q) := by funext q; abel
    calc
      _ ≤ eLpNorm F (ENNReal.ofReal p) μ +
          eLpNorm (fun q => A q - F q) (ENNReal.ofReal p) μ := by
        conv_lhs => rw [hEq]
        exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by linarith))
      _ ≤ _ := by
        rw [show b+c+d = b+(c+d) by ring, ENNReal.ofReal_add hb (by positivity)]
        exact add_le_add hF hE
  have hprod : eLpNorm (fun q => u q * (2*‖A q‖+u q))
      (ENNReal.ofReal (p/2)) μ ≤ ENNReal.ofReal (d*(2*(b+c+d)+d)) := by
    apply lp_product_real (by linarith) hd hu
    apply lp_add_real (by linarith) (by positivity) hd _ hu
    apply lp_scale_real (by norm_num)
    rwa [eLpNorm_norm _ hmA]
  refine ⟨hE, (eLpNorm_mono_real ((hmA.norm.pow 2).sub hmQ) ?_).trans
    (lp_add_real (by linarith) (by positivity) he hprod hw)⟩
  intro q
  have ha : 0 ≤ u q := (norm_nonneg _).trans (h₂ q)
  have hdist : |‖A q‖ - ‖H q‖| ≤ u q := (abs_norm_sub_norm_le _ _).trans (h₂ q)
  have hn : ‖H q‖ ≤ ‖A q‖ + u q := by linarith [(abs_le.mp hdist).1]
  change |‖A q‖^2-Q q| ≤ _
  rw [show ‖A q‖^2-Q q =
    (‖A q‖^2-‖H q‖^2)+(‖H q‖^2-Q q) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h₃ q))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_comm]
  exact mul_le_mul hdist (by linarith) (by positivity) ha

section Rows

variable {Y E I J E' : Type*} [Fintype Y] [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']

private theorem row_bound_real {E' : Type*} [NormedAddCommGroup E']
    {V : Type*} [Fintype V] (hp : 1 ≤ p) (f : V → Ω → E')
    (hf : ∀ y, AEStronglyMeasurable (f y) μ)
    (a : V → ℝ) (ha : ∀ y, 0 ≤ a y) {B H : ℝ} (hB : ∑ y, a y ≤ B) (_hH : 0 ≤ H)
    (h : ∀ y, eLpNorm (f y) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal H) :
    eLpNorm (fun q => ∑ y, a y * ‖f y q‖) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (B*H) := by
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg (fun y _ => ha y) |>.trans hB)]
  exact (row_norm hp hf a ha h).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal hB) _)

private theorem row_sq_bound {E' V : Type*} [NormedAddCommGroup E'] [Fintype V]
    (hp : 2 ≤ p) (f : V → Ω → E') (hf : ∀ y, AEStronglyMeasurable (f y) μ)
    (a : V → ℝ) (ha : ∀ y, 0 ≤ a y) {B H : ℝ} (hB : ∑ y, a y ≤ B) (hH : 0 ≤ H)
    (h : ∀ y, eLpNorm (f y) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal H) :
    eLpNorm (fun q => ∑ y, a y * ‖f y q‖^2) (ENNReal.ofReal (p/2)) μ ≤
      ENNReal.ofReal (B*H^2) := by
  have hb (y : V) : eLpNorm (fun q => ‖f y q‖^2) (ENNReal.ofReal (p/2)) μ ≤
      ENNReal.ofReal (H^2) := by
    rw [norm_sq_lp (by linarith) _ (hf y), ENNReal.ofReal_pow hH]
    gcongr
    exact h y
  have h' := row_bound_real (p := p/2) (by linarith) (fun y q => ‖f y q‖^2)
    (fun y => (hf y).norm.pow 2) a ha hB (sq_nonneg H) hb
  simpa [Real.norm_eq_abs, abs_pow] using h'

/-- Moment application of the three pointwise transport estimates. The prediction
truncation has absolute row error at most g². -/
theorem transport_row_comparison (hp : 2 ≤ p)
    (A H' : Ω → E) (h : Y → Ω → E) (dh : I → Ω → E) (T : J → Ω → E')
    (Z : Ω → ℝ) (P P₀ a : Y → ℝ) (a₁ : I → ℝ) (a₂ : J → ℝ)
    (g B M H D : ℝ) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hZ : ∀ q, 0 ≤ Z q)
    (ha : ∀ y, 0 ≤ a y) (ha₁ : ∀ y, 0 ≤ a₁ y) (ha₂ : ∀ y, 0 ≤ a₂ y)
    (hrows : (∑ y, a y) ≤ B ∧ (∑ y, a₁ y) ≤ B ∧ (∑ y, a₂ y) ≤ B)
    (hrow₀ : ∑ y, |P₀ y| ≤ B) (htail : ∑ y, |P y-P₀ y| ≤ g^2)
    (hmA : AEStronglyMeasurable A μ)
    (hmh : ∀ y, AEStronglyMeasurable (h y) μ)
    (hmd : ∀ y, AEStronglyMeasurable (dh y) μ)
    (hmT : ∀ y, AEStronglyMeasurable (T y) μ)
    (hmZ : ∀ (r : ℕ), 1 ≤ r → r ≤ 2 → ∀ y,
      AEStronglyMeasurable (fun q => Z q ^ r • h y q) μ ∧
      eLpNorm (fun q => Z q ^ r • h y q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (M*H))
    (hh : ∀ y, eLpNorm (h y) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal H)
    (hd : ∀ y, eLpNorm (dh y) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal D)
    (hT : ∀ y, eLpNorm (T y) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (M*g^2*H))
    (hpoint : ∀ q,
      ‖H' q - ∑ y, P y • h y q‖ ≤ g*Z q * ∑ y, a y * ‖h y q‖ ∧
      ‖A q-H' q‖ ≤ g^2*Z q^2*(∑ y, a y * ‖h y q‖) + ∑ y, a₂ y * ‖T y q‖ ∧
      |‖H' q‖^2 - ∑ y, P y * ‖h y q‖^2| ≤
        (∑ y, a₁ y * ‖dh y q‖^2) + g^2*Z q^2 * ∑ y, a y * ‖h y q‖^2) :
    let K₁ := B*M+1+2*B*M
    let K₂ := 2*B*M*(2*(B+K₁)+2*B*M)+B*M^2+1+B
    eLpNorm (fun q => A q - ∑ y, P₀ y • h y q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (K₁*g*H) ∧
    eLpNorm (fun q => ‖A q‖^2 - ∑ y, P₀ y * ‖h y q‖^2)
      (ENNReal.ofReal (p/2)) μ ≤ ENNReal.ofReal (K₂*(D^2+g^2*H^2)) := by
  intro K₁ K₂
  let z₁ := fun y q => Z q ^ (1:ℕ) • h y q
  let z₂ := fun y q => Z q ^ (2:ℕ) • h y q
  let v := fun q => g * (∑ y, a y * ‖z₁ y q‖) + ∑ y, |P y-P₀ y| * ‖h y q‖
  let u := fun q => g^2 * (∑ y, a y * ‖z₂ y q‖) + ∑ y, a₂ y * ‖T y q‖
  let w := fun q => (∑ y, a₁ y * ‖dh y q‖^2) +
    g^2 * (∑ y, a y * ‖z₁ y q‖^2) + ∑ y, |P y-P₀ y| * ‖h y q‖^2
  let F := fun q => ∑ y, P₀ y • h y q
  let Q := fun q => ∑ y, P₀ y * ‖h y q‖^2
  have hZ₁ := hmZ 1 le_rfl (by decide)
  have hZ₂ := hmZ 2 (by decide) le_rfl
  have hBg : 0 ≤ B := by linarith
  have hMg : 0 ≤ M := by linarith
  have hgg : g^2 ≤ g := by nlinarith
  have hv : eLpNorm v (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((B*M+1)*g*H) := by
    have h := lp_add_real (by linarith : 1 ≤ p) (by positivity : 0 ≤ g*(B*(M*H)))
      (by positivity : 0 ≤ g^2*H)
      (lp_scale_real hg (row_bound_real (by linarith) z₁ (fun y => (hZ₁ y).1)
        a ha hrows.1 (by positivity) (fun y => (hZ₁ y).2)))
      (row_bound_real (by linarith) h hmh _ (fun _ => abs_nonneg _) htail hH hh)
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_right hgg hH]
  have hu : eLpNorm u (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2*B*M*g^2*H) := by
    have h := lp_add_real (by linarith : 1 ≤ p) (by positivity : 0 ≤ g^2*(B*(M*H)))
      (by positivity : 0 ≤ B*(M*g^2*H))
      (lp_scale_real (sq_nonneg g) (row_bound_real (by linarith) z₂
        (fun y => (hZ₂ y).1) a ha hrows.1 (by positivity) (fun y => (hZ₂ y).2)))
      (row_bound_real (by linarith) T hmT a₂ ha₂ hrows.2.2 (by positivity) hT)
    exact h.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
  have hw : eLpNorm w (ENNReal.ofReal (p/2)) μ ≤
      ENNReal.ofReal (B*D^2+(B*M^2+1)*g^2*H^2) := by
    have h₁ := row_sq_bound hp dh hmd a₁ ha₁ hrows.2.1 hD hd
    have h₂ := lp_scale_real (sq_nonneg g)
      (row_sq_bound hp z₁ (fun y => (hZ₁ y).1) a ha hrows.1
        (show 0 ≤ M*H by positivity) (fun y => (hZ₁ y).2))
    have h₃ := row_sq_bound hp h hmh _ (fun _ => abs_nonneg _) htail hH hh
    have h := lp_add_real (by linarith : 1 ≤ p/2)
      (by positivity : 0 ≤ B*D^2 + g^2*(B*(M*H)^2)) (by positivity : 0 ≤ g^2*H^2)
      (lp_add_real (by linarith) (by positivity) (by positivity) h₁ h₂) h₃
    exact h.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
  have hF : eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B*H) := by
    rw [ENNReal.ofReal_mul hBg]
    exact (row_action (by linarith) h (fun (_ : Unit) => P₀) (fun _ => hrow₀) ()).trans
      (mul_le_mul_right (Finset.sup_le fun y _ => hh y) _)
  have hmF : AEStronglyMeasurable F μ := by
    have hf := Finset.aestronglyMeasurable_sum (μ := μ) Finset.univ
      (f := fun y => P₀ y • h y) fun y _ => (hmh y).const_smul _
    have he : F = ∑ y, P₀ y • h y := by ext q; simp [F]
    rw [he]
    exact hf
  have hmQ : AEStronglyMeasurable Q μ := by
    have hf := Finset.aestronglyMeasurable_sum (μ := μ) Finset.univ
      (f := fun y q => P₀ y * ‖h y q‖^2) fun y _ =>
        aestronglyMeasurable_const.mul ((hmh y).norm.pow 2)
    have he : Q = ∑ y, fun q => P₀ y * ‖h y q‖^2 := by ext q; simp [Q]
    rw [he]
    exact hf
  have hlin (q : Ω) : ‖H' q - F q‖ ≤ v q := by
    have he : H' q - F q = (H' q - ∑ y, P y • h y q) +
        ∑ y, (P y-P₀ y) • h y q := by
      simp only [F, sub_smul, Finset.sum_sub_distrib]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [v, z₁, pow_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hZ q),
        Finset.mul_sum, mul_assoc, mul_left_comm] using (hpoint q).1
    · exact (norm_sum_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
  have hsecond (q : Ω) : ‖A q-H' q‖ ≤ u q := by
    simpa only [u, z₂, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Z q)),
      Finset.mul_sum, mul_assoc, mul_left_comm] using (hpoint q).2.1
  have hsq (q : Ω) : |‖H' q‖^2-Q q| ≤ w q := by
    have he : ‖H' q‖^2-Q q = (‖H' q‖^2-∑ y, P y*‖h y q‖^2) +
        ∑ y, (P y-P₀ y)*‖h y q‖^2 := by
      simp only [Q, sub_mul, Finset.sum_sub_distrib]; ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [z₁, pow_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hZ q),
        mul_pow, Finset.mul_sum, mul_assoc, mul_left_comm] using (hpoint q).2.2
    · refine (Finset.abs_sum_le_sum_abs (fun y => (P y-P₀ y)*‖h y q‖^2)
        Finset.univ).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h y q‖)]
  obtain ⟨he₁, he₂⟩ := square_errors hp A H' F Q v u w
    (by positivity) (by positivity) (by positivity) (by positivity)
    hmA hmF hmQ hF hv hu hw hlin hsecond hsq
  have hsmall : 2*B*M*g^2*H ≤ 2*B*M*g*H := by gcongr
  refine ⟨he₁.trans (ENNReal.ofReal_le_ofReal ?_), he₂.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · dsimp [K₁]; linarith
  · have hA : B*H+(B*M+1)*g*H+2*B*M*g^2*H ≤ (B+K₁)*H := by
      have h : (B*M+1)*g*H ≤ (B*M+1)*H := by
        have ht := mul_le_mul_of_nonneg_left hg₁ (show 0 ≤ B*M+1 by positivity)
        simpa only [mul_one] using mul_le_mul_of_nonneg_right ht hH
      have h' : 2*B*M*g^2*H ≤ 2*B*M*H := by
        have ht := mul_le_mul_of_nonneg_left (hgg.trans hg₁)
          (show 0 ≤ 2*B*M by positivity)
        simpa only [mul_one] using mul_le_mul_of_nonneg_right ht hH
      dsimp [K₁]; linarith
    have hU : 2*B*M*g^2*H ≤ 2*B*M*H := by
      have ht := mul_le_mul_of_nonneg_left (hgg.trans hg₁)
        (show 0 ≤ 2*B*M by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right ht hH
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 2)) hU)
      (show 0 ≤ 2*B*M*g^2*H by positivity)
    have hK : 0 ≤ 2*B*M*(2*(B+K₁)+2*B*M)+B*M^2+1 := by
      dsimp [K₁]; positivity
    dsimp [K₂]
    nlinarith only [hmul, mul_nonneg hK (sq_nonneg D), mul_nonneg hBg (sq_nonneg (g*H))]

end Rows

end SigmaModel.PinGrowthProof
