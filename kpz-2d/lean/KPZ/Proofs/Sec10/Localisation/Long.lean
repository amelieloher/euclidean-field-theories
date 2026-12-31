module

public import KPZ.Proofs.Sec10.Localisation.Edge
public import KPZ.Proofs.Sec10.Localisation.MeshTail
import KPZ.Proofs.Sec10.Localisation.Transport
import KPZ.Proofs.Sec10.Stationary.Scales
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-! The long active part of the path in Proposition 10.5,
Steps 2 and 3 of its proof. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

private theorem clamp_excursion {a b s u D : ℝ} (ha : a ≤ s) (hb : u ≤ b) (y : Plane) :
    Path.clamp a b ⁻¹' segmentExcursion s u D y = segmentExcursion s u D y := by
  ext X
  have he (r : ℝ) (hr : r ∈ Icc s u) : Path.clamp a b X r = X r := by
    change X (max a (min b r)) = _
    rw [min_eq_right (hr.2.trans hb), max_eq_right (ha.trans hr.1)]
  change (∃ r ∈ Icc s u, D < ‖Path.clamp a b X r - y‖) ↔ ∃ r ∈ Icc s u, D < ‖X r - y‖
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, he r hr ▸ h⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, he r hr ▸ h⟩⟩

/-- After accounting for the free end, the remaining excursion probability
is bounded by the dyadic jump sum and the final bridge excursions. -/
public theorem stationary_long_tail (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ H : Ωl → Height, Measurable H → Pl.map H = μ →
    Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξl (Ici 0 ×ˢ univ)) Pl →
    ∀ (t b : ℝ), 2 ≤ t → 1 ≤ b →
      K * growthRadius η d v P ξ (max (t + b) 2) ≤ l.toReal →
    ∀ (y : Plane) (ν : Kernel Ωl (Plane × Plane)) [IsMarkovKernel ν],
      (∀ᵐ ω ∂Pl, ν ω = (maximiser (t + b) (H ω) y).prod (Measure.dirac y)) →
      ∀ M : ℝ, 1 ≤ M →
        let L := sampledLaw η d v Pl ξl (Icc 0 t) 0 (t + b) ν
        let R := M * growthRadius η d v P ξ (max (t + b) 2)
        L (Prod.snd ⁻¹' segmentExcursion 0 (t + b) R y) ≤
          L (Prod.snd ⁻¹' segmentExcursion t (t + b) (R / 2) y) + ENNReal.ofReal (C * M ^ (-p)) := by
  obtain ⟨G, δ, hG, hδ, hRat⟩ := KPZ.StationaryProof.stationary_growth_ratios η Cw hw₁
  obtain ⟨K, hK, hedge⟩ := stationary_edge_tail η Cw hw₁
  obtain ⟨B, c, hB, hc, hlast⟩ := last_piece_tail η Cw hw₁
  refine ⟨K * G, one_le_mul_of_one_le_of_one_le hK hG, ?_⟩
  intro p hp
  obtain ⟨Ce, hCe, hedge⟩ := hedge (p + 12) (by linarith)
  let C₁ := Ce * ((5 * (2 + G) * 32) ^ 2 * (32 * G) ^ (p + 10))
  let C₂ := B * ((p + 2) / c) ^ (p + 2)
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨2 * C₁ + C₂, by positivity, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ H hH hmap hind
    t b ht hb hside y ν _ hν M hM L R
  let T := max (t + b) 2
  let A := twoEndedGrowthSize η d v P ξ
  let r := growthRadius η d v P ξ
  let U := t + b
  let Q := μ.prod Pl
  let ζ : NoiseSpace l → Height × Ωl → ℝ := fun f q => ξl f q.2
  have hU : 0 < U := by dsimp only [U]; linarith
  have htU : t ≤ U := by dsimp only [U]; linarith
  have hT : 2 ≤ T := le_max_right _ _
  have htT : t ≤ T := htU.trans (le_max_left _ _)
  have ht₀ : 0 < t := by linarith
  have hA (s : ℝ) : 1 ≤ A s := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA₀ (s : ℝ) := zero_lt_one.trans_le (hA s)
  have hrT : 0 < r T := Real.sqrt_pos.2 (mul_pos (by linarith) (hA₀ T))
  have hrT₂ : t ≤ (r T) ^ 2 := by
    change t ≤ (Real.sqrt (T * A T)) ^ 2
    rw [Real.sq_sqrt (mul_nonneg (by linarith) (hA₀ T).le)]
    exact htT.trans (le_mul_of_one_le_right (by linarith) (hA T))
  have hR : 0 < R := mul_pos (zero_lt_one.trans_le hM) hrT
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hw.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨κ₀, hκ₀, hκ₀eq⟩ := maximiserMeasurable.2.2.2 (U + 2) (by linarith) l hl hlt y
  let κ := κ₀ ×ₖ Kernel.const Height (Measure.dirac y)
  have hκ (h : Height) (hh : IsPeriodic l h) : κ h = (maximiser (t + b + 2) h y).prod (Measure.dirac y) :=
    by simp only [κ, Kernel.prod_apply, Kernel.const_apply, hκ₀eq _ hh, U]
  let ν' : Kernel (Height × Ωl) (Plane × Plane) := κ.comap Prod.fst measurable_fst
  let L' := sampledLaw η d v Q ζ (Icc (-2) t) (-2) U ν'
  have heq {s D : ℝ} (hs : 0 ≤ s) :
      L (Prod.snd ⁻¹' segmentExcursion s U D y) =
        L' (Prod.snd ⁻¹' segmentExcursion s U D y) := by
    have he := extend_stationary_start hξl hw.d_pos hw.v_pos.le hdl hlt hμ hH hmap hind
      (a := 2) (u := U) (t := t) (by norm_num) hU ht₀.le htU y ν hν κ hκ
      (segmentExcursion s U D y) (measurable_segmentExcursion ..)
    rw [clamp_excursion hs le_rfl] at he
    exact he
  obtain ⟨J, hJ, hJ'⟩ := exists_last_mesh ht
  have hstep {j : ℕ} (hj : j ≤ J) : 2 ≤ meshLength t j :=
    hJ.trans (meshLength_min ht₀.le hj)
  have hcomp := (KPZ.StationaryProof.stationary_scale_comparison hA hG hδ
    (hRat Ω P ξ hξ d v hw)).1
  have hg (j : ℕ) (hj : j ≤ J) :
      r (meshLength t j) ≤ G * (5 / 7 : ℝ) ^ j * r T :=
    mesh_radius ht₀ htT hG hA (fun s hs hst => (hcomp s T hs hst).1) j (hstep hj)
  have hside' (j : ℕ) (hj : j ≤ J) : K * r (meshLength t j) ≤ l.toReal := by
    have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 5 / 7) (by norm_num : (5 / 7 : ℝ) ≤ 1) (n := j)
    calc
      _ ≤ K * (G * (5 / 7 : ℝ) ^ j * r T) := mul_le_mul_of_nonneg_left (hg j hj) (zero_le_one.trans hK)
      _ = ((K * G) * r T) * (5 / 7 : ℝ) ^ j := by ring
      _ ≤ (K * G) * r T := mul_le_of_le_one_right (by positivity) h
      _ ≤ _ := hside
  have mesh_bounds (j i : ℕ) (hi : i < 2 ^ j) :
      0 ≤ meshTime t j i ∧ meshTime t j (i + 1) ≤ t ∧
        meshTime t j (i + 1) - meshTime t j i = meshLength t j := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← meshTime_zero t j]
      exact meshTime_mono ht₀ j (Nat.zero_le _)
    · exact (meshTime_mono ht₀ j (Nat.succ_le_of_lt hi)).trans_eq (meshTime_endpoint t j)
    · rw [meshTime_succ, add_sub_cancel_left]
  have hJumps : L' (Prod.snd ⁻¹' (⋃ j : Fin (J + 1), ⋃ i : Fin (2 ^ j.val),
      meshJump t R y j.val i.val)) ≤ ENNReal.ofReal (2 * C₁ * M ^ (-p)) := by
    rw [mul_assoc]
    refine measure_mesh_jumps (mul_nonneg hC₁.le (Real.rpow_nonneg (zero_le_one.trans hM) _)) y J ?_
    intro j i
    have hj : j.val ≤ J := by omega
    obtain ⟨ha, hat, he⟩ := mesh_bounds j.val i.val i.isLt
    have hgap : meshTime t j.val i.val + 2 ≤ meshTime t j.val (i.val + 1) := by
      linarith only [he, hstep hj]
    let rj := r (meshLength t j.val)
    have hrj : 0 < rj := Real.sqrt_pos.2
      (mul_pos (meshLength_pos ht₀ _) (hA₀ _))
    exact mesh_jump_tail hrj hrT hM hp hG hCe.le y j.val i.val (hg _ hj) fun z => by
      have hh := hedge l hl₈ hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw μ hμ
        (meshTime t j.val i.val) (meshTime t j.val (i.val + 1)) t b ha hgap hat hb
        (he ▸ hside' _ hj) y z κ hκ (meshStep R j.val / rj)
        (by unfold meshStep; positivity)
      rw [he] at hh
      have hD : meshStep R j.val / rj * rj = meshStep R j.val := div_mul_cancel₀ _ hrj.ne'
      simpa only [L', R, U, ν', rj, r, hD] using hh
  have hLast : L' (Prod.snd ⁻¹' (⋃ i : Fin (2 ^ J), betweenExcursion
      (meshTime t J i.val) (meshTime t J (i.val + 1)) R y)) ≤ ENNReal.ofReal (C₂ * M ^ (-p)) := by
    rw [preimage_iUnion]
    refine (measure_finite_union L' _ (C := C₂ * M ^ (-p) / t) (by positivity) ?_).trans ?_
    · intro i
      obtain ⟨ha, hat, he⟩ := mesh_bounds J i.val i.isLt
      have hab : meshTime t J i.val < meshTime t J (i.val + 1) := by linarith only [he, hJ]
      exact (hlast hξl hw hl₈ hdl μ κ ha hab hat hb (by linarith only [he, hJ']) hR.le y).trans
        (ENNReal.ofReal_le_ofReal (last_piece_power hp hB hc hM ht hrT hrT₂))
    · apply ENNReal.ofReal_le_ofReal
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, div_le_iff₀ ht₀]
      have hnum : (2 : ℝ) ^ J ≤ t := by
        have h := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ J)).1 hJ
        linarith
      rw [mul_comm (C₂ * M ^ (-p)) t]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
  rw [heq le_rfl, heq ht₀.le]
  have hsub := preimage_mono (f := (Prod.snd : (Height × Ωl) × Path → Path))
    (mesh_excursion_subset (t := t) (b := b) (show 0 ≤ b by linarith) hR.le y J)
  refine (measure_mono hsub).trans ?_
  simp only [preimage_union]
  refine ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) hLast)).trans ?_
  refine (add_le_add (add_le_add le_rfl hJumps) le_rfl).trans_eq ?_
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

end KPZ.LocalisationProof
