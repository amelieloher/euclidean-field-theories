module

public import SigmaModel.Proofs.Lift.Uncut.Bounds
public import SigmaModel.Proofs.Tools.AngleGrowth.Iteration

/-! PinTensorLeading, L4409–L4411 and L4474–L4477. Polynomial strength bounds
on the wide output chart are needed for the Gaussian tails even when a common-frame
coordinate sup norm does not bound the Euclidean length of each output spin. -/

public section

namespace SigmaModel.PinLeading

open Bg LiftFlatScore LiftUncutSmoothProof Filter Set MeasureTheory ProbabilityTheory
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- A fixed finite inverse order has polynomial strength bounds on the wide chart.
The exponent here may depend on that order. -/
theorem wide_velocity_jets (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (J r : ℕ) (Cjet : ℕ → ℝ) :
    ∃ K : ℝ, ∃ E : ℕ, 0 < K ∧
      ∀ (D : LiftStepData n L), ChartReady D → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e α (p : D.CommonCoords), ‖p.1‖ < radius D →
        LiftFlatScore.JetAt r (commonVelocity D e α) p (K * D.strength ^ E) := by
  classical
  obtain ⟨Es, hs⟩ := commonSource_jets n L r hn φ A F σpoly Bpoly d
  obtain ⟨Bs, hBs, hsrc⟩ := hs Cjet
  obtain ⟨Ew, hw⟩ := commonScore_jets n L r hn φ A F σpoly Bpoly d
  obtain ⟨Bw, hBw, hscore⟩ := hw Cjet
  obtain ⟨K, M, hK, hgauss⟩ := LiftUncutSmoothProof.gaussian_data_jets n L r hn φ A F
    c C hc hcC
  let A₀ := K + 4 * (L : ℝ)^2 * n
  have hA₀ : 1 ≤ A₀ := by dsimp [A₀]; linarith [show 0 ≤ 4*(L:ℝ)^2*n by positivity]
  choose H E hH hiter using fun j : ℕ =>
    Tools.gaussianG0_param_contract_iterate_growth A₀ 80 M r 0 0 0 j hA₀
  obtain ⟨G, hG, hangle⟩ := Tools.gaussianG0_param_growth A₀ 80 M r 0 hA₀
  let Q := ∑ j ∈ Finset.range (J+1), G * H j * Bs * Bw ^ j
  let Dpow := ∑ j ∈ Finset.range (J+1), (Es + Ew*j + E j + (M+80)*(r+1))
  refine ⟨Q, Dpow, ?_, ?_⟩
  · dsimp [Q]
    exact Finset.sum_pos' (fun j _ => by positivity [hH j]) ⟨0, by simp, by positivity [hH 0]⟩
  intro D hr hJ hl hupper hspec e α p hp
  let s := Real.log D.strength
  let S : Set (D.OutputCoord → ℝ) := Metric.ball 0 (radius D)
  let P := commonCov D e
  let m := LiftUncutSmoothProof.commonMean D e
  let R := fun w => Tools.gaussianSampleFactor c⁻¹ (P w)
  let f := LiftUncutSmoothProof.commonSource D e α
  let W := fun p i => commonScore D e i p
  let T := fun (v : D.CommonCoords → ℝ) (p : D.CommonCoords) =>
    -(∑ i, W p i * gaussianG0 (P p.1) (m p.1) (fun z => v (p.1,z)) p.2 i)
  have hS (w : D.OutputCoord → ℝ) (hw : w ∈ S) : ‖w‖ ≤ radius D := by
    have hh : ‖w‖ < radius D := by simpa [S, Metric.mem_ball, dist_zero_right] using hw
    exact hh.le
  have hp' : p.1 ∈ S := by simpa [S, Metric.mem_ball, dist_zero_right] using hp
  have hg w (hw : w ∈ S) :=
    hgauss D hr hl.2.1 hl.1 hl.2.2.1 hupper hspec e w (hS w hw)
  have hcard : (Fintype.card D.InputCoord : ℝ) ≤ A₀ * s ^ 80 :=
    (LiftChartBounds.aux_card_le n L hr.hs).trans (mul_le_mul_of_nonneg_right
      (by dsimp [A₀]; linarith) (by positivity [hr.hs]))
  have hpK : K ≤ A₀ := le_add_of_nonneg_right (by positivity)
  have hm (w : D.OutputCoord → ℝ) (hw : w ∈ S) : LiftFlatScore.JetAt r m w (A₀ * s ^ M) :=
    (hg w hw).1.mono (mul_le_mul_of_nonneg_right hpK (by positivity [hr.hs]))
  have hR (w : D.OutputCoord → ℝ) (hw : w ∈ S) : LiftFlatScore.JetAt r R w (A₀ * s ^ M) :=
    (hg w hw).2.1.mono (mul_le_mul_of_nonneg_right hpK (by positivity [hr.hs]))
  have hLaw (w : D.OutputCoord → ℝ) (hw : w ∈ S) :=
    (hg w hw).2.2
  have hterm (j : ℕ) (i : D.InputCoord) :
      LiftFlatScore.JetAt r (fun y => gaussianG0 (P y.1) (m y.1) (fun z => (T^[j] f) (y.1,z)) y.2 i)
        p (G * (H j * (Bs * D.strength ^ Es) * (Bw * D.strength ^ Ew)^j * s ^ E j) *
          s ^ ((M+80)*(r+1))) := by
    have h := hiter j s (Bs * D.strength ^ Es) (Bw * D.strength ^ Ew)
      S P m R W f hr.hs (by positivity [hr.positive]) (by positivity [hr.positive])
      Metric.isOpen_ball hcard hLaw hm hR
      (fun i w hw z => by simpa [W] using hscore D hr hl e (w,z) (hS w hw) i)
      (fun w hw z => by simpa [f] using hsrc D hr hl e α (w,z) (hS w hw))
    have h' := hangle s (H j * (Bs * D.strength ^ Es) *
      (Bw * D.strength ^ Ew)^j * s ^ E j) S P m R (T^[j] f) hr.hs
      (by positivity [hH j,hr.positive,hr.hs]) Metric.isOpen_ball hcard hLaw hm hR
      (fun w hw z => by simpa [T] using h (w,z) hw) i p hp'
    simpa using h'
  have hslice (j : ℕ) (w : D.OutputCoord → ℝ) :
      (fun z => (T^[j] f) (w,z)) =
        (spinInverseStep (P w) (m w) (fun z => commonPerturbation D e (w,z)))^[j]
          (fun z => f (w,z)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change -(∑ i, commonScore D e i (w,z) *
        gaussianG0 (P w) (m w) (fun z => (T^[j] f) (w,z)) z i) = _
      rw [ih]
      rfl
  have hb := hr.hb
  have hs_b : s ≤ D.strength := Real.log_le_self hr.positive.le
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ => by positivity [hH j]
  apply SpinAuxPotential.jet_pi (mul_nonneg hQ (pow_nonneg hr.positive.le _))
  intro i
  have he : (fun p => commonVelocity D e α p i) =
      fun p => ∑ j ∈ Finset.range (J+1),
        gaussianG0 (P p.1) (m p.1) (fun z => (T^[j] f) (p.1,z)) p.2 i := by
    funext q
    simp only [commonVelocity, hJ, liftInverseScalar, spinInverse, hslice, P, m, f]
  rw [he]
  refine (LiftFlatScore.JetAt.sum (Finset.range (J+1)) fun j _ => hterm j i).mono ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ G * H j * Bs * Bw ^ j * D.strength ^ (Es + Ew*j + E j + (M+80)*(r+1)) := by
      rw [pow_add, pow_add, pow_add, pow_mul, mul_pow]
      have h₁ : s ^ E j ≤ D.strength ^ E j :=
        pow_le_pow_left₀ (by linarith [hr.hs]) hs_b _
      have h₂ : s ^ ((M+80)*(r+1)) ≤ D.strength ^ ((M+80)*(r+1)) :=
        pow_le_pow_left₀ (by linarith [hr.hs]) hs_b _
      calc
        _ ≤ G * (H j * (Bs * D.strength ^ Es) * (Bw ^ j * (D.strength ^ Ew)^j) *
            D.strength ^ E j) * D.strength ^ ((M+80)*(r+1)) := by
          rw [← pow_mul s (M+80) (r+1)]
          have hfac : 0 ≤ H j * (Bs * D.strength ^ Es) *
              (Bw ^ j * (D.strength ^ Ew)^j) := by positivity [hH j, hr.positive]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hfac) hG.le)
            h₂ (pow_nonneg (by linarith [hr.hs]) _) (by positivity [hH j, hr.positive])
        _ = _ := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb (Finset.single_le_sum
          (f := fun j => Es + Ew*j + E j + (M+80)*(r+1)) (fun _ _ => Nat.zero_le _) hj))
        (by positivity [hH j])

/-- The part of the wide spin chart needed for estimates on the clipped input. -/
structure WidePair (D : LiftStepData n L) (e : Sph n) (p : Config (JointSite D) n) : Prop where
  outputPos : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n)
  inputPos : ∀ x : Fine D, 0 < inner ℝ (p (Sum.inr (D.chart.parent x)) : Amb n)
    (p (Sum.inl x) : Amb n)
  outputCoord : ‖(ambientCoords D e (ambientConfig p)).1‖ < radius D
  outputSmall : ∀ j : Coarse D, ‖spinProj (e : Amb n) (p (Sum.inr j) : Amb n)‖ ≤ 1/2
  inputSmall : ∀ x : Fine D, ‖physicalInput (spinTriple D e x (ambientConfig p))‖ ≤ 1/2

private theorem coord_jet {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {f : E → I → ℝ} {p : E} {B : ℝ}
    (hf : LiftFlatScore.JetAt r f p B) (i : I) :
    LiftFlatScore.JetAt r (fun y => f y i) p B := by
  let P : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [P, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm u i
  exact (hf.map P).mono (mul_le_of_le_one_left hf.nonneg hP)

/-- Uniform ambient lift jets on the wide chart, at any fixed order. -/
theorem wide_ambient_jets (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (J r : ℕ) (Cjet : ℕ → ℝ) :
    ∃ K : ℝ, ∃ E : ℕ, 0 < K ∧
      ∀ (D : LiftStepData n L), ChartReady D → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e x α (p : Config (JointSite D) n), WidePair D e p →
        LiftFlatScore.JetAt r (ambientUncut D e x α) (ambientConfig p) (K * D.strength ^ E) := by
  obtain ⟨V,E,hV,hvel⟩ := wide_velocity_jets (L := L) hn φ A F σpoly Bpoly d c C hc hcC J r Cjet
  obtain ⟨A₁,hA₁,ha⟩ := ambientCoords_jets n r
  obtain ⟨B,hB,hcol⟩ := ambientColumn_jets n r
  obtain ⟨P,hP,hpred⟩ := prediction_row_bound A F L
  let W := r.factorial * V * A₁^r
  let H := (n:ℝ) * (2^r * B * W)
  refine ⟨P+H,E+r,by positivity,?_⟩
  intro D hr hJ hl hupper hspec e x α p hp
  have hb' := hr.hb
  have hbpos := hr.positive
  have hanti j := (hp.outputPos j).le
  have hcoords := ha L D hr e p hanti
  have h := hcoords.comp (hvel D hr hJ hl hupper hspec e α
    (ambientCoords D e (ambientConfig p)) hp.outputCoord)
  have hA : 1 ≤ A₁*D.strength := one_le_mul_of_one_le_of_one_le hA₁ hb'
  rw [max_eq_right hA] at h
  have hjet : LiftFlatScore.JetAt r
      (fun u => commonVelocity D e α (ambientCoords D e u)) (ambientConfig p)
        (W*D.strength^(E+r)) := by
    refine h.mono ?_
    dsimp [W]
    simp only [mul_pow, pow_add]
    ring_nf
    exact le_rfl
  have hcol' j := hcol L D e x j p (by rw [real_inner_comm]; exact hanti _)
    (hp.outputSmall _) (hp.inputSmall _)
  have hsum := (LiftFlatScore.JetAt.sum Finset.univ fun j _ =>
    (hcol' j).mul (coord_jet hjet (x.1,j))).smul (spinNoise D.strength)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hnoise : ‖spinNoise D.strength‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (noise_pos hr).le, spinNoise]
    exact inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr.hb)
  have hcorr : LiftFlatScore.JetAt r
      (fun u => spinNoise D.strength * ∑ j : Fin n,
        ambientColumn D e x j u * commonVelocity D e α (ambientCoords D e u) (x.1,j))
        (ambientConfig p) (H*D.strength^(E+r)) := by
    refine hsum.mono ?_
    calc
      _ ≤ 1 * ((n:ℝ)*(2^r*B*(W*D.strength^(E+r)))) :=
        mul_le_mul_of_nonneg_right hnoise (by positivity)
      _ = _ := by dsimp [H]; ring
  have hgrid : D.grid.side = L := by rw [hl.1]; rfl
  have hbnd : ‖liftPlaneKernel (LiftUncut.pred D) x α‖ ≤ P := by
    have hrow := hpred n D hl.2.1 hgrid hl.2.2.1 hl.2.2.2.1 x.1
    unfold liftPlaneKernel
    simp only [Matrix.of_apply]
    split
    · exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ α.1)).trans hrow
    · simpa only [norm_zero] using hP.le
  have hpj := (LiftFlatScore.JetAt.const r (liftPlaneKernel (LiftUncut.pred D) x α)
    (ambientConfig p)).mono hbnd
  refine (hpj.add hcorr).mono ?_
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hP.le (one_le_pow₀ hb')) le_rfl

end

end SigmaModel.PinLeading
