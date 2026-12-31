module

public import SigmaModel.Statements.Cal.Pinned
import SigmaModel.Statements.Cal.Assembly
import SigmaModel.Proofs.Cal.ResidualAgreement.Compare
import SigmaModel.Proofs.Cal.ResidualAgreement.Radius
import SigmaModel.Proofs.Cal.PinnedKernel.Proof
import SigmaModel.Proofs.Cal.Assembled.CalPinnedExterior
import SigmaModel.Proofs.Cal.PinnedOneSite.Main
import SigmaModel.Proofs.Cal.PinnedOneSite.BoundarySum
import SigmaModel.Proofs.Cal.EntropyTransfer.Variation
import SigmaModel.Proofs.Stiff.HistoryInput.Geometry
import SigmaModel.Proofs.Hist.Log.Tools

/-!
# CalResidualAgreement

P2:L4693–4697. Pin each exterior at its own centres. On the common free sites,
the wall factors agree, and local increments of the regular energy and the history
factor control the variation of the normalized density.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open SigmaModel.Compact SigmaModel.Cal SigmaModel.Stiff

namespace SigmaModel.CalResidualAgreement

private theorem error_bound {C K η b a m v d : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : 1 ≤ b) (hm : 0 < m) (hA : 0 ≤ a) (hme : m ≤ d) (hmη : m ≤ η)
    (hmv : m ≤ v) (radius : ℕ) (M : ℝ)
    {B F : ℝ} (hB : B ≤ a * (2 * (↑(radius / 3) : ℝ) + 1)^2)
    (hF : F ≤ (M + 1)^2 * B) :
    let l := radius / 3
    let ext := C * b * a * Real.exp (-d*l)
    let pin := b * F * Real.exp (-η*l) + K * B * Real.exp (-v*l)
    ext + (2 * pin + ext) ≤
      (2 * (C + (M+1)^2 + K) * (8 * (2/m)^2 * Real.exp m)) *
        b * a * Real.exp (-(m/6)*radius) := by
  intro l ext pin
  let f := (2 * (l : ℝ) + 1)^2
  let E := Real.exp (-m*l)
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  have hf : 1 ≤ f := by dsimp only [f]; nlinarith
  have hexp (z : ℝ) (hz : m ≤ z) : Real.exp (-z*l) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) hl)
  have h₁ : ext ≤ C * b * a * f * E := by
    dsimp only [ext]
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) hf) (hexp d hme)
      (Real.exp_nonneg _) (by positivity)
  have h₂ : b * F * Real.exp (-η*l) ≤ b * ((M+1)^2 * (a*f)) * E := by
    have hF' : F ≤ (M+1)^2 * (a*f) :=
      hF.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF' (by linarith)) (hexp η hmη)
      (Real.exp_nonneg _) (by positivity)
  have h₃ : K * B * Real.exp (-v*l) ≤ K * (b * (a*f)) * E := by
    have hB' : B ≤ b * (a*f) := hB.trans (le_mul_of_one_le_left (by positivity) hb)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB' hK) (hexp v hmv)
      (Real.exp_nonneg _) (by positivity)
  have hcoef : 0 ≤ 2 * (C + (M+1)^2 + K) * b * a := by positivity
  calc
    ext + (2 * pin + ext) ≤
        (2 * (C + (M+1)^2 + K) * b * a) * (f * E) := by
      dsimp only [pin]
      linarith only [h₁, h₂, h₃]
    _ ≤ (2 * (C + (M+1)^2 + K) * b * a) *
        (8 * (2/m)^2 * Real.exp m * Real.exp (-(m/6)*radius)) :=
      mul_le_mul_of_nonneg_left (square_radius_decay hm radius) hcoef
    _ = _ := by ring

private theorem short_radius_bound {b N : ℝ} (hb : 1 ≤ b) (hN : 1 ≤ N)
    {c : ℝ} (hc : 0 ≤ c) {R₀ radius : ℕ} (hr : radius < R₀) :
    1 ≤ Real.exp (c * R₀) * b * N * Real.exp (-c * radius) := by
  have hR : (radius : ℝ) ≤ R₀ := by exact_mod_cast hr.le
  have he : 1 ≤ Real.exp (c * R₀) * Real.exp (-c * radius) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hR hc])
  calc
    1 ≤ (Real.exp (c * R₀) * Real.exp (-c * radius)) * (b*N) :=
      one_le_mul_of_one_le_of_one_le he (one_le_mul_of_one_le_of_one_le hb hN)
    _ = _ := by ring

private theorem assemble (exterior : CalPinnedExterior.Stmt) : CalResidualAgreement.Stmt := by
  unfold CalResidualAgreement.Stmt CalPinnedExterior.Stmt at *
  apply Cal.forLargeRules_mono _ exterior
  intro r hr ⟨C, d, hC, hd, Hₑ, hHₑ, exterior⟩
  obtain ⟨Hₚ, _, kernels⟩ := CalPinnedKernel.proof r hr
  obtain ⟨K, v, Hₕ, hK, hv, hHₕ, history⟩ := chain_history hr
  have hη : 0 < r.η := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hσ : 0 < r.t.σ := hr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
  let H₀ := max Hₕ (max Hₑ Hₚ)
  let R₀ := 3 * (r.s₀ + 2*r.j)
  let m := min d (min r.η v)
  let c := m/6
  let Cshort := Real.exp (c * R₀)
  let Clong := 2 * (C + ((r.L : ℝ)+1)^2 + K) * (8 * (2/m)^2 * Real.exp m)
  have hm : 0 < m := lt_min hd (lt_min hη hv)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨max Cshort Clong, c, 1, (Real.exp_pos _).trans_le (le_max_left _ _), hc,
    H₀, hHₕ.trans (le_max_left _ _), ?_⟩
  intro s hs D hH hD i g V V' hV hV' A radius hA hVV' read
  have S := stageFacts hr hD i
  have hhist := history s hs D ((le_max_left _ _).trans hH) hD i
  have hClock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hD.2.2.2.2.2.2.2.2.2.1
  have hb : 1 ≤ D.b i.val :=
    hHₕ.trans ((le_max_left _ _).trans (hH.trans (hClock.2.2.1 i.val (by omega))))
  have hmread : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  have := (S.residual V hV).1
  have := (S.residual V' hV').1
  have := CalEntropyTransfer.isProbabilityMeasure_map' (Cal.residual D r i V) hmread
  have := CalEntropyTransfer.isProbabilityMeasure_map' (Cal.residual D r i V') hmread
  rw [pow_one]
  by_cases hrad : radius < R₀
  · have hTV := CalEntropyTransfer.tv_le_one_of_prob
        ((Cal.residual D r i V).map read) ((Cal.residual D r i V').map read)
    have hOne := ENNReal.toReal_mono ENNReal.one_ne_top hTV
    rw [ENNReal.toReal_one] at hOne
    have hsmall : 1 ≤ Cshort * D.b i.val * A.card * Real.exp (-c*radius) :=
      short_radius_bound hb (by exact_mod_cast hA.card_pos) hc.le hrad
    refine hOne.trans (hsmall.trans ?_)
    gcongr
    exact le_max_left _ _
  let l := radius / 3
  let B := Compact.neighbourhood A l
  have hl : r.s₀ + 2*r.j ≤ l := by dsimp only [R₀] at hrad; dsimp only [l]; omega
  let e := C * D.b i.val * A.card * Real.exp (-d*l)
  let p := D.b i.val * (freeSites g B).card * Real.exp (-r.η*l) + K * B.card * Real.exp (-v*l)
  have hb₀ : 0 ≤ D.b i.val := zero_le_one.trans hb
  have he : 0 ≤ e := mul_nonneg (mul_nonneg (mul_nonneg hC.le hb₀) (Nat.cast_nonneg _))
    (Real.exp_nonneg _)
  have hp : 0 ≤ p := add_nonneg
    (mul_nonneg (mul_nonneg hb₀ (Nat.cast_nonneg _)) (Real.exp_nonneg _))
    (mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg _)) (Real.exp_nonneg _))
  have hHₚ' : Hₚ ≤ s.H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  obtain ⟨J, hJ, hk⟩ := kernels s hs D hHₚ' hD i B
  have hHₑ' : Hₑ ≤ s.H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  obtain ⟨hF, hfirst⟩ := exterior_fibre S hV J (hk V hV).1 (hk V hV).2 hσ.le (A := A) he
    (exterior s hs D hHₑ' hD i V hV A B l hA (fun _ hx => hx))
  obtain ⟨hF', hlast⟩ := exterior_fibre S hV' J (hk V' hV').1 (hk V' hV').2 hσ.le (A := A) he
    (exterior s hs D hHₑ' hD i V' hV' A B l hA (fun _ hx => hx))
  have hmid := compare_centres S hhist hK.le hσ (zero_le_one.trans hb) A hA radius hl V V' hVV'
    hF hF'
  rw [Bg.TotalVariation.symm] at hlast
  have hTV : Bg.tv ((Cal.residual D r i V).map read) ((Cal.residual D r i V').map read) ≤
      ENNReal.ofReal (e + (2*p + e)) := by
    have hp₂ : 0 ≤ 2*p := mul_nonneg (by norm_num) hp
    rw [ENNReal.ofReal_add he (add_nonneg hp₂ he), ENNReal.ofReal_add hp₂ he]
    exact (Bg.TotalVariation.triangle _ _ _).trans (add_le_add hfirst
      ((Bg.TotalVariation.triangle _ _ _).trans (add_le_add hmid hlast)))
  have hgL : g.L = r.L := hD.2.1
  have hB : (B.card : ℝ) ≤ (A.card : ℝ) * (2 * (l : ℝ) + 1)^2 := by
    exact_mod_cast HistLog.card_neighbourhood_le A l
  have hFcard : ((freeSites g B).card : ℝ) ≤ ((r.L : ℝ) + 1)^2 * (B.card : ℝ) := by
    have h := CompactHistoryInput.card_children S.legal B
    rw [show (s.grid hs true i).L = r.L from hgL] at h
    exact_mod_cast h
  have hnum := error_bound hC.le hK.le hb hm (Nat.cast_nonneg A.card)
    (min_le_left d _) ((min_le_right d _).trans (min_le_left _ _))
    ((min_le_right d _).trans (min_le_right _ _)) radius r.L hB hFcard
  have hEtot := add_nonneg he (add_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hp) he)
  refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hTV).trans_eq
    (ENNReal.toReal_ofReal hEtot)).trans (hnum.trans ?_)
  gcongr
  exact le_max_right _ _

end SigmaModel.CalResidualAgreement

namespace SigmaModel

/-- P2:L4693–4697, agreement of the residual laws on the tested window. -/
theorem CalResidualAgreement.proof : CalResidualAgreement.Stmt :=
  CalResidualAgreement.assemble
    (CalPinnedExterior.proof_of CalPinnedOneSite.proof CalPinnedBoundarySum.proof)

end SigmaModel
