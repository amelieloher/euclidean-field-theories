module

public import SigmaModel.Statements.JoinCont.PathAssembly

/-! # `JoinContExteriorDensity` and `JoinContAnnulusTransfer`
C4–C5 (P2:L4152–4171, L4500–4519). Unit disk bounds inside an exterior path, and the
copy of an exterior deformation to a second field that agrees outside the inner disk.

-/

public section

open MeasureTheory Set

namespace SigmaModel

namespace JoinContAnnulusTransfer

/-- The open annulus is open. -/
theorem isOpen_annulus (a b : ℝ) : IsOpen (joinContAnnulus a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The frontier of an annulus has measure zero. -/
theorem volume_frontier_annulus (a b : ℝ) : volume (frontier (joinContAnnulus a b)) = 0 := by
  have h : frontier (joinContAnnulus a b) ⊆ Metric.sphere 0 a ∪ Metric.sphere 0 b := by
    refine (frontier_inter_subset _ _).trans ?_
    rintro x (hx | hx)
    · left
      have := frontier_lt_subset_eq continuous_const continuous_norm hx.1
      simpa using (this : a = ‖x‖).symm
    · right
      have := frontier_lt_subset_eq continuous_norm continuous_const hx.2
      simpa using (this : ‖x‖ = b)
  refine measure_mono_null h (measure_union_null ?_ ?_) <;>
    exact Measure.addHaar_sphere volume _ _

end JoinContAnnulusTransfer

open JoinContAnnulusTransfer in
/-- Unit disk bounds inside `b` pass through an exterior path at radius `a > b + 1`. -/
theorem JoinContExteriorDensity.proof : JoinContExteriorDensity.Stmt := by
  intro R a b G H hb hba haR v w p hv hp z hz
  have e := (joinContHomotopyCalculus _ _ _ _ _ _ hp).2.2.1
  have hz' : ‖z‖ ≤ b := by simpa [joinContDisk] using hz
  have h1 := hv z (by
    simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right]; linarith)
  refine le_trans (le_of_eq ?_) h1
  refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x hx => ?_
  refine joinCont_density_congr (U := Metric.ball 0 a) Metric.isOpen_ball ?_ ?_
  · intro y hy
    refine e fun hy' => ?_
    have : ‖y‖ < a := by simpa using hy
    exact absurd hy'.1 (not_lt.2 this.le)
  · have hx' : ‖x - z‖ ≤ 1 := by simpa [dist_eq_norm] using hx
    have := norm_le_norm_add_norm_sub' x z
    simp only [Metric.mem_ball, dist_zero_right]
    linarith

open JoinContAnnulusTransfer in
/-- An exterior deformation is copied to a field that agrees outside the inner disk. -/
theorem JoinContAnnulusTransfer.proof : JoinContAnnulusTransfer.Stmt := by
  intro R l a b H hl hla hab hbR v v' w p hv' heq hp
  have hv : JoinContRegular R v := by
    have h := hp.2.2.1 0 (by simp)
    rw [hp.1] at h
    exact h.1
  obtain ⟨p0, p1, hreg, cp, dp, K, hK, lp⟩ := hp
  have hsub : joinContAnnulus a b ⊆ joinContDisk R := by
    intro x hx
    simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right]
    linarith [hx.2]
  set q : ℝ → JoinContField := fun t x => v' x + p t x - v x with hq
  have out : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (q t) (p t) (joinContDisk l)ᶜ := by
    intro t _ x hx
    simp [hq, ← heq hx]
  have inn : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (q t) v' (joinContAnnulus a b)ᶜ := by
    intro t ht x hx
    simp [hq, (hreg t ht).2.1 hx]
  have reg : ∀ t ∈ Icc (0 : ℝ) 1, JoinContRegular R (q t) := by
    intro t ht
    refine ⟨(hv'.1.add (hreg t ht).1.1).sub hv.1, fun x hx => ?_⟩
    by_cases h : x ∈ joinContDisk l
    · rw [inn t ht, hv'.2 x hx]
      intro hx'
      have : ‖x‖ ≤ l := by simpa [joinContDisk] using h
      linarith [hx'.1]
    · rw [out t ht h]
      exact (hreg t ht).1.2 x hx
  have en : ∀ t ∈ Icc (0 : ℝ) 1, joinContEnergy (q t) (joinContDisk R) -
      joinContEnergy v' (joinContDisk R) = joinContEnergy (p t) (joinContDisk R) -
      joinContEnergy v (joinContDisk R) := by
    intro t ht
    have m := (isOpen_annulus a b).measurableSet
    have hd : joinContDisk R ⊆ joinContDisk (R + 1) :=
      Metric.closedBall_subset_closedBall (by linarith)
    have mD : MeasurableSet (joinContDisk R) := Metric.isClosed_closedBall.measurableSet
    rw [joinCont_energy_split hv' (reg t ht) m (volume_frontier_annulus a b) (inn t ht) mD hd,
      joinCont_energy_split hv (hreg t ht).1 m (volume_frontier_annulus a b)
        (hreg t ht).2.1 mD hd]
    have hO : IsOpen (joinContDisk l)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hs : joinContDisk R ∩ joinContAnnulus a b ⊆ (joinContDisk l)ᶜ := by
      rintro x ⟨_, hx⟩ hx'
      have : ‖x‖ ≤ l := by simpa [joinContDisk] using hx'
      linarith [hx.1]
    congr 1 <;> refine setIntegral_congr_fun (mD.inter m) fun x hx => ?_
    · exact joinCont_density_congr hO (out t ht) (hs hx)
    · exact (joinCont_density_congr hO heq (hs hx)).symm
  have cc : ∀ {u : JoinContField}, JoinContRegular R u →
      ContinuousOn (fun tx : ℝ × E2 => u tx.2) (Icc 0 1 ×ˢ joinContRegion R) := fun hu =>
    hu.1.continuousOn.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have dc : ∀ {u : JoinContField}, JoinContRegular R u →
      ContinuousOn (fun tx : ℝ × E2 => fderiv ℝ u tx.2) (Icc 0 1 ×ˢ joinContRegion R) := fun hu =>
    (hu.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have q1 : q 1 = fun x => v' x + w x - v x := by simp [hq, p1]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨q 1, q, ⟨by funext x; simp [hq, p0], rfl, ?_, ?_, ?_, K, hK, ?_⟩, ?_, ?_⟩
  · intro t ht
    refine ⟨reg t ht, inn t ht, ?_⟩
    linarith [en t ht, (hreg t ht).2.2]
  · exact ((cc hv').add cp).sub (cc hv)
  · refine (((dc hv').add dp).sub (dc hv)).congr fun tx htx => ?_
    have df : ∀ {u : JoinContField}, JoinContRegular R u → DifferentiableAt ℝ u tx.2 := fun hu =>
      ((hu.1.differentiableOn (by norm_num)) tx.2 htx.2).differentiableAt
        (Metric.isOpen_ball.mem_nhds htx.2)
    change fderiv ℝ (v' + p tx.1 - v) tx.2 = _
    rw [fderiv_sub ((df hv').add (df (hreg _ htx.1).1)) (df hv),
      fderiv_add (df hv') (df (hreg _ htx.1).1)]
    rfl
  · intro s hs t ht x hx
    have := lp s hs t ht x hx
    have e : ∀ a b c d : Amb 3, a + b - d - (a + c - d) = b - c := by
      intros
      abel
    simpa [hq, e] using this
  · intro x hx
    rw [out 1 h1 hx, p1]
  · rw [en 1 h1, p1]

end SigmaModel
