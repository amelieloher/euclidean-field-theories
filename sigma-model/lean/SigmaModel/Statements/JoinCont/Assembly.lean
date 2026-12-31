module

public import SigmaModel.Statements.JoinCont.Continuum
public import SigmaModel.Statements.JoinCont.PathAssembly

/-! # l.del.join/continuum, C4–C5, P2:L4152–4171 and L4500–4519
Assembly from the crude join, exterior stages, and interior contractions.
Both alternatives use the same radius, and the jump count precedes Dmin.
-/

@[expose] public section

namespace SigmaModel

private theorem widenInsertion {ψ : ℝ → ℝ} {D R : ℝ} {S T : Set E2}
    {v w : JoinContField} (h : JoinContInsertion ψ D R S v w)
    (hs : S ⊆ T) (ht : T ⊆ Metric.ball 0 R) :
    JoinContInsertion ψ D R T v w := by
  obtain ⟨z, t, d, A, O, hpos, hd, hd₁, hz, _, hp, heq, he⟩ := h
  exact ⟨z, t, d, A, O, hpos, hd, hd₁, hz.trans hs, ht, hp, heq, he⟩

/-- Widen the common support and height bound of a chain. -/
theorem widenChain (hc : JoinContHomotopyCalculus.Stmt)
    {ψ : ℝ → ℝ} {D R H H' : ℝ} {S T : Set E2}
    {v w : JoinContField} {n : ℕ} (h : JoinContChain ψ D R S H n v w)
    (hs : S ⊆ T) (ht : T ⊆ Metric.ball 0 R) (hh : H ≤ H') :
    JoinContChain ψ D R T H' n v w := by
  induction h with
  | refl hv he => exact .refl hv (he.trans hh)
  | hom p hp =>
    exact .hom p ((hc _ _ _ _ _ p hp).2.2.2.2 T H' hs hh)
  | jump hv hw he he' hp =>
    exact .jump hv hw (he.trans hh) (he'.trans hh)
      (hp.imp (fun h => widenInsertion h hs ht) (fun h => widenInsertion h hs ht))
  | trans _ _ ih ih' => exact .trans ih ih'

/-- Reverse a chain while preserving its jump count, support and height. -/
theorem reverseChain (hc : JoinContHomotopyCalculus.Stmt)
    {ψ : ℝ → ℝ} {D R H : ℝ} {S : Set E2}
    {v w : JoinContField} {n : ℕ} (h : JoinContChain ψ D R S H n v w) :
    JoinContChain ψ D R S H n w v := by
  induction h with
  | refl hv he => exact .refl hv he
  | hom p hp => exact .hom _ (hc _ _ _ _ _ p hp).2.2.2.1
  | jump hv hw he he' hp => exact .jump hw hv he' he hp.symm
  | @trans _ _ _ m n _ _ ih ih' =>
    simpa only [Nat.add_comm m n] using JoinContChain.trans ih' ih

private theorem annulus_subset_ball {a R : ℝ} :
    joinContAnnulus a R ⊆ Metric.ball (0 : E2) R := by
  intro x hx
  simpa only [Metric.mem_ball, dist_zero_right] using hx.2

private theorem common_flat {v w : JoinContField} {l r : ℝ} {c : Amb 3}
    (hlr : l < r) (heq : Set.EqOn v w (joinContDisk l)ᶜ) :
    joinFlattenInterior v r c = joinFlattenInterior w r c := by
  funext x
  by_cases h : ‖x‖ < r
  · simp [joinFlattenInterior, h]
  · have hx : x ∈ (joinContDisk l)ᶜ := by
      simp only [joinContDisk, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
      linarith [le_of_not_gt h]
    simp only [joinFlattenInterior, ite_eq_right h]
    exact heq hx

/-- Assembly of C5, including the finite jump bound and the radius independent
of Dmin. The elementary exterior iteration is a separate statement. -/
theorem joinContinuum_of_localPaths
    (hc : JoinContHomotopyCalculus.Stmt)
    (hbound : JoinContDiskBound.Stmt)
    (hcrude : JoinContCrudeJoin.Stmt)
    (hstages : JoinContExteriorStages.Stmt)
    (hdensity : JoinContExteriorDensity.Stmt)
    (hinterior : JoinContContract.Stmt) : JoinContinuum.Stmt := by
  intro ψ hψ l G α hl hG hα
  let δ := min (α / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδα : 2 * δ ≤ α := by linarith [min_le_left (α / 4) (1 : ℝ)]
  obtain ⟨b, F, hb, hF, hbase⟩ := hcrude ψ hψ l G hl hG
  obtain ⟨m, hm⟩ := exists_nat_ge (F / (δ / 4))
  have hm' : F ≤ (m : ℝ) * (δ / 4) := (div_le_iff₀ (by positivity)).mp hm
  let a := b + 2
  obtain ⟨R, hR, hstage⟩ := hstages l a G δ hl (by dsimp [a]; linarith) hG hδ hδ1 m
  have hbR : b < R := by dsimp [a] at hR; linarith
  have haR : a < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨C, hC, hE⟩ := hbound
  let I := 2 * C * G * R ^ 2 + 2 * F + 4 * δ
  obtain ⟨N, hN⟩ := exists_nat_ge (I / (4 * Real.pi))
  have hN' : I ≤ (N : ℝ) * (4 * Real.pi) :=
    (div_le_iff₀ (by positivity)).mp hN
  refine ⟨R, N, by linarith, ?_⟩
  intro D hD v w hv hw hvg hwg heq
  let E := fun u : JoinContField => joinContEnergy u (joinContDisk R)
  let H := max (E v) (E w) + α
  have hvE : E v ≤ C * G * R ^ 2 := hE R G hR1 hG v hv hvg R hR1 le_rfl
  have hwE : E w ≤ C * G * R ^ 2 := hE R G hR1 hG w hw hwg R hR1 le_rfl
  let c : Sph 3 := ⟨EuclideanSpace.single 2 (1 : ℝ), by simp⟩
  obtain ⟨v', w', p, p', hp, hp', heq', hcase⟩ := hstage v w hv hw hvg hwg heq c
  obtain ⟨hv', hv'E, _, _, _⟩ := hc _ _ _ _ _ _ hp
  obtain ⟨hw', hw'E, _, _, _⟩ := hc _ _ _ _ _ _ hp'
  have hv'E' : E v' ≤ E v + δ := hv'E
  have hw'E' : E w' ≤ E w + δ := hw'E
  have hpH : JoinContChain ψ D R (Metric.ball 0 R) H 0 v v' :=
    .hom p ((hc _ _ _ _ _ _ hp).2.2.2.2 _ _ annulus_subset_ball
      (show E v + δ ≤ H by dsimp [H]; linarith [le_max_left (E v) (E w)]))
  have hp'H : JoinContChain ψ D R (Metric.ball 0 R) H 0 w w' :=
    .hom p' ((hc _ _ _ _ _ _ hp').2.2.2.2 _ _ annulus_subset_ball
      (show E w + δ ≤ H by dsimp [H]; linarith [le_max_right (E v) (E w)]))
  have countBound {n : ℕ} (hn : 4 * Real.pi * n ≤ I) : n ≤ N := by
    have hmul : 4 * Real.pi * (n : ℝ) ≤ 4 * Real.pi * (N : ℝ) :=
      hn.trans (by rw [mul_comm (4 * Real.pi)]; exact hN')
    have hnN : (n : ℝ) ≤ (N : ℝ) :=
      (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * Real.pi)).mp hmul
    exact_mod_cast hnN
  rcases hcase with ⟨r, har, hrR, hvr, hwr⟩ | ⟨hrelease, hrelease'⟩
  · have hr : 0 < r := by dsimp [a] at har; linarith
    obtain ⟨n, hn, hnE⟩ := hinterior ψ hψ R r δ D hr hrR hδ hD v' c hv' hvr
    obtain ⟨n', hn', hn'E⟩ := hinterior ψ hψ R r δ D hr hrR hδ hD w' c hw' hwr
    have hnH : JoinContChain ψ D R (Metric.ball 0 R) H n
        v' (joinFlattenInterior v' r c) :=
      widenChain hc hn (Metric.ball_subset_ball hrR.le) (by rfl)
        (show E v' + δ ≤ H by dsimp [H]; linarith [le_max_left (E v) (E w)])
    have hn'H : JoinContChain ψ D R (Metric.ball 0 R) H n'
        w' (joinFlattenInterior w' r c) :=
      widenChain hc hn' (Metric.ball_subset_ball hrR.le) (by rfl)
        (show E w' + δ ≤ H by dsimp [H]; linarith [le_max_right (E v) (E w)])
    have hflat := common_flat (show l < r by dsimp [a] at har; linarith) heq'
      (c := (c : Amb 3))
    rw [← hflat] at hn'H
    refine ⟨n + n', countBound ?_, ?_⟩
    · dsimp [I]
      push_cast
      change 4 * Real.pi * (n : ℝ) ≤ E v' + δ at hnE
      change 4 * Real.pi * (n' : ℝ) ≤ E w' + δ at hn'E
      linarith
    · simpa only [Nat.zero_add] using
        JoinContChain.trans (JoinContChain.trans hpH hnH)
          (reverseChain hc (JoinContChain.trans hp'H hn'H))
  · have hvg' := hdensity R a b G _ (by linarith) (by dsimp [a]; linarith)
      haR v v' p hvg hp
    have hwg' := hdensity R a b G _ (by linarith) (by dsimp [a]; linarith)
      haR w w' p' hwg hp'
    obtain ⟨n, hn, hnE⟩ := hbase R hbR D hD v' w' hv' hw' hvg' hwg' heq'
    have hrv : E v' ≤ E v - m * (δ / 4) := hrelease
    have hrw : E w' ≤ E w - m * (δ / 4) := hrelease'
    have hcap : max (E v') (E w') + F ≤ H := by
      rcases le_total (E v') (E w') with h | h
      · rw [max_eq_right h]
        dsimp [H]; linarith [le_max_right (E v) (E w)]
      · rw [max_eq_left h]
        dsimp [H]; linarith [le_max_left (E v) (E w)]
    have hnH := widenChain hc hn (Metric.ball_subset_ball hbR.le) (by rfl) hcap
    refine ⟨n, countBound ?_, ?_⟩
    · change 4 * Real.pi * n ≤ E v' + E w' + 2 * F at hnE
      dsimp [I]
      linarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        (show 0 ≤ δ / 4 by positivity)]
    · simpa only [Nat.zero_add, Nat.add_zero] using JoinContChain.trans
        (JoinContChain.trans hpH hnH) (reverseChain hc hp'H)

private theorem deletionEnergy {R r : ℝ} (hr : r < R) {v w : JoinContField}
    (hv : JoinContRegular R v) (hw : JoinContRegular R w)
    (he : Set.EqOn w v (joinContDisk r)ᶜ)
    (hg : joinContEnergy w (joinContDisk r) + 4 * Real.pi ≤ joinContEnergy v (joinContDisk r)) :
    joinContEnergy w (joinContDisk R) + 4 * Real.pi ≤ joinContEnergy v (joinContDisk R) := by
  have hs : joinContDisk r ⊆ joinContDisk R := Metric.closedBall_subset_closedBall hr.le
  have hR : joinContDisk R ⊆ joinContDisk (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hb : MeasureTheory.volume (frontier (joinContDisk r)) = 0 :=
    MeasureTheory.measure_mono_null Metric.frontier_closedBall_subset_sphere
      (MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (0 : E2) r)
  have hm (s : ℝ) : MeasurableSet (joinContDisk s) := Metric.isClosed_closedBall.measurableSet
  have h := joinCont_energy_split hv hw (hm r) hb he (hm R) hR
  rw [Set.inter_eq_right.mpr hs] at h
  linarith

/-- Delete the round disks in order, adding the individual energy gains. -/
theorem joinContDeleteFamily_of_deleteOne (hOne : JoinContDeleteOne.Stmt) :
    JoinContDeleteFamily.Stmt := by
  intro ψ hψ R r Dmin hr hR hD m
  induction m with
  | zero =>
    intro z t D O v hv hf
    have he : joinFlattenInterior v r joinNorth = v := by
      funext x
      by_cases hx : ‖x‖ < r
      · have hn := hf.2.2.2 x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          (fun i => Fin.elim0 i)
        simp [joinFlattenInterior, hx, hn]
      · simp [joinFlattenInterior, hx]
    rw [he]
    exact ⟨.refl hv le_rfl, by simpa using joinCont_energy_nonneg v (joinContDisk r)⟩
  | succ m ih =>
    intro z t D O v hv hf
    obtain ⟨w, hw, hp, hrest, hgain, hflat⟩ := hOne ψ hψ R r Dmin hr hR hD m z t D O v hv hf
    obtain ⟨hchain, hcount⟩ := ih _ _ _ _ w hw hrest
    have he' : Set.EqOn w v (joinContDisk r)ᶜ := by
      obtain ⟨_, _, _, _, _, _, _, _, hS, _, _, he, _⟩ := hp
      exact he.mono (Set.compl_subset_compl.2 (hS.trans Metric.ball_subset_closedBall))
    have hgain' := deletionEnergy hR hv hw he' hgain
    have hle : joinContEnergy w (joinContDisk R) ≤ joinContEnergy v (joinContDisk R) := by
      linarith [Real.pi_pos]
    have hdisk : Metric.ball (0 : E2) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball hR.le
    have hfirst : JoinContChain ψ Dmin R (Metric.ball 0 r) (joinContEnergy v (joinContDisk R))
        1 v w := .jump hv hw le_rfl hle (Or.inr hp)
    have htail := widenChain joinContHomotopyCalculus hchain Set.Subset.rfl hdisk hle
    rw [hflat] at htail
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_comm 1 m, Nat.succ_eq_add_one] using hfirst.trans htail
    · push_cast
      linarith

end SigmaModel

