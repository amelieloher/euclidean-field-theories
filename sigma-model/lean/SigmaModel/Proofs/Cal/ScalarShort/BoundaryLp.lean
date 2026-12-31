module

public import SigmaModel.Proofs.Cal.ScalarShort.Prediction
public import SigmaModel.Proofs.Cal.ScalarShort.Convolution
public import SigmaModel.Proofs.Cal.ScalarLong.Norms
public import SigmaModel.Proofs.Cal.ScalarLong.Test

/-!
# Prediction error as an Lp estimate, CalScalarShort, P2:L5031–5036

Apply the even convolution estimate in the normed space of Lp random fields.
-/

public section

namespace SigmaModel.CalScalarShort

open MeasureTheory ProbabilityTheory Compact Stiff Cal
open scoped ENNReal NNReal Matrix

noncomputable section

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure Ω} {p : ℝ≥0}
variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules}

private theorem average_offsetSum (i j : Fin (s.J+1)) (hij : i ≤ j) (y : s.LevelSite true j)
    (f : s.LevelSite true i → F) :
    let l := s.L^(j.val-i.val)
    let R := s.sideAt true i
    average s hs true i j f y = ((l : ℝ)^2)⁻¹ •
      offsetSquareSum (step R R 0) (step R R 1) l f (referenceCorner s i j y) := by
  intro l R
  refine (reference_average_offsets hs hij f y).trans ?_
  unfold offsetSquareSum
  apply congrArg (fun q : F => ((l : ℝ)^2)⁻¹ • q)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ext <;> simp [step, Prod.smul_def, nsmul_eq_mul, add_assoc]

private theorem boundary_Lp {R : ℕ} [NeZero R] (hp : 1 ≤ p) (K : Site R R → ℝ)
    (hK : ∀ z, K (-z) = K z) (hrow : ∑ z, K z = 1)
    (v : Site R R → Ω → F) (hv : ∀ x, MemLp (v x) (p : ℝ≥0∞) μ) {B : ℝ}
    (hB : ∀ x m, euclidLp μ p (fun ω => v (x+step R R m) ω-v x ω) ≤ B)
    (l : ℕ) (o : Site R R) :
    let f := fun ω => offsetSquareSum (step R R 0) (step R R 1) l
      (fun x => (∑ z, K z • v (x+z) ω) - v x ω) o
    MemLp f (p : ℝ≥0∞) μ ∧
      euclidLp μ p f ≤ l*B*(∑ z, |K z| * (siteDist (0 : Site R R) z : ℝ)^2) := by
  intro f
  have : Fact ((1:ℝ≥0∞) ≤ p) := ⟨by exact_mod_cast hp⟩
  let V := fun x => (hv x).toLp (v x)
  have hV : ∀ᵐ ω ∂μ, ∀ x, V x ω = v x ω := by
    rw [ae_all_iff]
    exact fun x => (hv x).coeFn_toLp
  let W := fun x => (∑ z, K z • V (x+z)) - V x
  have hW (x : Site R R) : ⇑(W x) =ᵐ[μ] fun ω => (∑ z, K z • v (x+z) ω)-v x ω := by
    have hZ : ∀ᵐ ω ∂μ, ∀ z, (⇑(K z • V (x+z))) ω = K z • V (x+z) ω := by
      rw [ae_all_iff]
      exact fun z => Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_sub (∑ z, K z • V (x+z)) (V x),
      Lp.coeFn_finsetSum Finset.univ (fun z => K z • V (x+z)), hZ,hV] with ω h₁ h₂ h₃ h₄
    rw [show W x = (∑ z, K z • V (x+z))-V x by rfl, h₁, Pi.sub_apply, h₂, Finset.sum_apply]
    simp only [h₃,h₄]
  let U := offsetSquareSum (step R R 0) (step R R 1) l W o
  have hU : ⇑U =ᵐ[μ] f := by
    let s₀ := Finset.range l
    let x := fun (a b : ℕ) => o+a • step R R 0+b • step R R 1
    have ha : ∀ᵐ ω ∂μ, ∀ a, (⇑(∑ b ∈ s₀, W (x a b))) ω = ∑ b ∈ s₀, W (x a b) ω := by
      rw [ae_all_iff]
      intro a
      exact (Lp.coeFn_finsetSum s₀ (fun b => W (x a b))).mono fun ω he =>
        he.trans (Finset.sum_apply _ _ _)
    have hw := ae_all_iff.mpr hW
    filter_upwards [Lp.coeFn_finsetSum s₀ (fun a => ∑ b ∈ s₀, W (x a b)), ha, hw] with ω h₁ h₂ h₃
    change (⇑(∑ a ∈ s₀, ∑ b ∈ s₀, W (x a b))) ω = _
    rw [h₁, Finset.sum_apply]
    simp only [h₂,h₃, f, offsetSquareSum, s₀, x]
  have hmem := (Lp.memLp U).ae_eq hU
  have hb' (x : Site R R) m : ‖V (x+step R R m) - V x‖ ≤ B := by
    rw [show V (x+step R R m) - V x = ((hv (x+step R R m)).sub (hv x)).toLp
      (v (x+step R R m)-v x) by symm; exact MemLp.toLp_sub _ _, Lp.norm_toLp]
    exact hB x m
  have hh := norm_offsetSquareSum_convolution_le K hK hrow V hb' o l
  have he : euclidLp μ p f = ‖U‖ :=
    (congrArg ENNReal.toReal (eLpNorm_congr_ae hU.symm)).trans (Lp.norm_def U).symm
  exact ⟨hmem, he.le.trans hh⟩

/-- The boundary contribution to the short scalar error on a reference grid. -/
theorem prediction_error_le (hr : r.Valid) (hD : r.ChainInput D) (hp : 1 ≤ p)
    {M B : ℝ} (hM : ∀ (R : ℕ) [NeZero R],
      ∑ z : Site R R, Real.exp (-r.aPred * siteDist 0 z) * (siteDist 0 z : ℝ)^2 ≤ M)
    (i : Fin s.J) {j : Fin (s.J+1)} (hij : i.succ ≤ j) (y : s.LevelSite true j)
    (v : Ω → s.LevelSite true i.succ → F) (hv : ∀ x, MemLp (fun ω => v ω x) (p : ℝ≥0∞) μ)
    (hB : 0 ≤ B) (hbond : ∀ x m,
      euclidLp μ p (fun ω =>
        v ω (x+step (s.sideAt true i.succ) (s.sideAt true i.succ) m)-v ω x) ≤ B) :
    let g := s.grid hs true i
    let f := fun ω => average s hs true i.castSucc j
      (fun x => ∑ Y, g.P r.φ (D.incoming true i).K x Y • v ω Y) y -
        average s hs true i.succ j (v ω) y
    MemLp f (p : ℝ≥0∞) μ ∧
      euclidLp μ p f ≤ (r.B*M) * B / (s.L : ℝ)^(j.val-i.succ.val) := by
  intro g f
  let := g.coarse_pos
  let := s.levelNeZero hs true i.succ
  obtain ⟨hleg, hQ, -, -, -, hpred, hrow, -⟩ := hD.2.2.2.2.2.2.2.2.1 true i
  let K := (D.incoming true i).K
  let k := blockPredictionKernel i r.φ K
  have htr := incoming_translate (i := i) D r hD
  have hK := blockPrediction_even hleg hr.2.2.2.1 htr hQ.1
  have hsK := blockPrediction_row hrow
  let l := s.L^(j.val-i.succ.val)
  let o := referenceCorner s i.succ j y
  let d := fun ω => offsetSquareSum (step g.coarse g.coarse 0) (step g.coarse g.coarse 1) l
    (fun x => (∑ z, k z • v ω (x+z)) - v ω x) o
  have hf : f = fun q => (((l : ℝ)^2)⁻¹) • d q := by
    funext q
    change average s hs true i.castSucc j (fun x => ∑ Y, g.P r.φ K x Y • v q Y) y -
      average s hs true i.succ j (v q) y = _
    rw [CalScalarLong.average_trans (Fin.castSucc_le_succ i) hij]
    let u := fun x : s.LevelSite true i.succ =>
      average s hs true i.castSucc i.succ (fun x => ∑ Y, g.P r.φ K x Y • v q Y) x
    have hsplit := CalScalarLong.average_sub_smul (hs := hs) i.succ j u (v q) 1 y
    simp only [one_smul] at hsplit
    change average s hs true i.succ j u y - average s hs true i.succ j (v q) y = _
    rw [← hsplit]
    have he (x : s.LevelSite true i.succ) :
        average s hs true i.castSucc i.succ (fun z => ∑ Y, g.P r.φ K z Y • v q Y) x =
          ∑ Y : g.Y, k Y • v q (HAdd.hAdd (α := g.Y) (β := g.Y) x Y) :=
      average_predict_convolution (i := i) (φ := r.φ) (K := K) hleg htr (v q) x
    simp only [u, he, average_offsetSum i.succ j hij, d]
    rfl
  obtain ⟨hmem, hd⟩ := boundary_Lp (μ := μ) hp k hK hsK (fun X q => v q X) hv hbond l o
  rw [hf]
  refine ⟨hmem.const_smul _, ?_⟩
  change euclidLp μ p (((l : ℝ)^2)⁻¹ • d) ≤ _
  rw [CalScalarLong.euclidLp_const_smul, abs_of_nonneg (by positivity)]
  have hB' : 0 ≤ r.B := (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).le
  have hsK' : ∑ z, |k z| * (siteDist (0 : g.Y) z : ℝ)^2 ≤ r.B*M := by
    calc
      _ ≤ ∑ z : g.Y, r.B * (Real.exp (-r.aPred * siteDist 0 z) * (siteDist 0 z : ℝ)^2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (blockPrediction_abs_le hpred z) (sq_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hM g.coarse) hB'
  have hl : 0 < (l : ℝ) := by
    have := hs.2.1
    positivity
  have h1 := hd.trans (mul_le_mul_of_nonneg_left hsK' (mul_nonneg hl.le hB))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  have hl' : (s.L : ℝ)^(j.val-i.succ.val) = (l : ℝ) := (Nat.cast_pow _ _).symm
  rw [hl']
  change ((l : ℝ)^2)⁻¹ * (l*B*(r.B*M)) = (r.B*M)*B/(l : ℝ)
  field_simp

end

end SigmaModel.CalScalarShort
