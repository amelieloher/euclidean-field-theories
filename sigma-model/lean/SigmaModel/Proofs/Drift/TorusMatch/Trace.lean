module

public import SigmaModel.Proofs.Drift.TorusMatch.PeriodicMatrices
import SigmaModel.Proofs.Drift.MapFolding.Winding
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import all SigmaModel.Proofs.Step.Symmetry.Bounds

/-!
# Diagonal closures of the truncated precision, L2225–L2238

A composition of supported kernels is supported within the sum of their
radii. In particular the first and second powers of the radial correction
have no nontrivial diagonal period closure when their radii are short.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient LowExpansionAux

/-- Range of a kernel measured on the sites to which its labels are attached. -/
def KernelRange {A B G : Type} [AddCommGroup G]
    (T : Periods G) (p : A → G) (q : B → G) (R : ℝ) (K : A → B → ℝ) : Prop :=
  ∀ x y, K x y ≠ 0 → T.dist (p x) (q y) ≤ R

namespace KernelRange

variable {A B C G : Type} [AddCommGroup G] {T : Periods G}
  {p : A → G} {q : B → G} {u : C → G}

theorem mul {K : A → B → ℝ} {J : B → C → ℝ} {R S : ℝ}
    (hK : KernelRange T p q R K) (hJ : KernelRange T q u S J) :
    KernelRange T p u (R + S) (kerMul K J) := by
  intro x z hn
  have h : ∃ y, K x y * J y z ≠ 0 := by
    by_contra! hh
    apply hn
    unfold kerMul
    rw [tsum_congr hh, tsum_zero]
  obtain ⟨y,hy⟩ := h
  exact (ObsEnergy.dist_triangle T (p x) (q y) (u z)).trans
    (add_le_add (hK x y (fun e => hy (by rw [e, zero_mul])))
      (hJ y z (fun e => hy (by rw [e, mul_zero]))))

theorem transpose {K : A → B → ℝ} {R : ℝ}
    (hK : KernelRange T p q R K) : KernelRange T q p R (kerT K) := by
  intro y x h
  rw [ObsEnergy.dist_symm]
  exact hK x y h

theorem add {K J : A → B → ℝ} {R : ℝ}
    (hK : KernelRange T p q R K) (hJ : KernelRange T p q R J) :
    KernelRange T p q R (fun x y => K x y + J x y) := by
  intro x y hn
  by_cases h : K x y = 0
  · exact hJ x y (by simpa [h] using hn)
  · exact hK x y h

theorem cut (K : A → B → ℝ) (R : ℝ) :
    KernelRange T p q R (fun x y => if T.dist (p x) (q y) ≤ R then K x y else 0) := by
  intro x y h
  by_contra! hn
  exact h (ite_eq_right (not_le.mpr hn))

end KernelRange

private theorem row_range {G : Type} [AddCommGroup G] (T : Periods G)
    {K : EdgeOf G → EdgeOf G → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hK : KernelRange T Prod.fst Prod.fst R K) (c : ℝ) :
    KernelRange T rowSite id (R+1) (rowKer T.step c K) := by
  have hg : KernelRange T Prod.fst id 1 (gradKer T.step) :=
    fun e x h => ObsEnergy.grad_range T e x h
  have hm := hK.mul hg
  intro r x h
  unfold rowKer at h
  split_ifs at h with hr
  · exact (hg r.2 x (fun hz => h (by rw [hz, mul_zero]))).trans (by linarith)
  · exact hm r.2 x h

private theorem prec_range (I : FormalInput Lattice Lattice) {R : ℝ} (hR : 0 ≤ R)
    (hr : KernelRange I.fine Prod.fst Prod.fst R I.ops.root)
    (ha : KernelRange I.fine (I.fine.blockBase I.grid I.coarse) id R I.ops.avg) :
    KernelRange I.fine id id (2*(R+1)) I.prec := by
  have hrow := row_range I.fine hR hr I.c₀
  have h₁ := hrow.transpose.mul hrow
  have h₂ := ha.transpose.mul ha
  have h₁' : KernelRange I.fine id id (2*(R+1))
      (kerMul (kerT I.rows) I.rows) := by
    rw [show 2*(R+1) = (R+1)+(R+1) by ring]
    exact h₁
  have h₂' : KernelRange I.fine id id (2*(R+1))
      (kerMul (kerT I.ops.avg) I.ops.avg) :=
    fun x y h => (h₂ x y h).trans (by linarith)
  exact h₁'.add h₂'

private theorem covRadial_range (I : FormalInput Lattice Lattice)
    {n : ℕ} (φ : Leg Lattice Lattice → Amb n) (t : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hr : KernelRange I.fine Prod.fst Prod.fst R I.ops.root)
    (ha : KernelRange I.fine (I.fine.blockBase I.grid I.coarse) id R I.ops.avg)
    (hc : KernelRange I.fine id id R I.ops.cov) :
    KernelRange I.fine id id (R+2*(R+1))
      (fun x y => FormalInput.pathCovRadial I φ x y t) := by
  have hp := prec_range I hR hr ha
  have hrad : KernelRange I.fine id id (2*(R+1))
      (fun x y => FormalInput.pathRadial I φ x y t) := by
    intro x y hn
    apply hp x y
    intro h
    exact hn (by simp [FormalInput.pathRadial, h])
  exact hc.mul hrad

/-- A short supported square kernel on the plane has only the original
diagonal lift on the square quotient. -/
theorem KernelRange.diag_zero {K : Lattice → Lattice → ℝ} {R : ℝ}
    (hK : KernelRange Periods.plane id id R K) (s : ℕ) [NeZero s] (hs : R < s)
    (x y : Lattice) (hproj : (Periods.square s s).proj y = (Periods.square s s).proj x)
    (hne : y ≠ x) : K x y = 0 := by
  by_contra hn
  have hdist := hK x y hn
  rw [id_eq, id_eq, StepSymmetry.plane_dist] at hdist
  have hlong := DriftMapFold.square_long s (y-x) (sub_ne_zero.mpr hne)
    (by rw [map_sub, hproj, sub_self])
  linarith

/-- The trace term commutes with the quotient projection once the two
radial matrix powers have short range. -/
theorem trace_fold {Γ Y : Type} [AddGroup Γ] [AddCommGroup Y]
    {s : ℕ} [NeZero s]
    {P : PeriodQuotient Γ Lattice (Site s s)} {Q : PeriodQuotient Γ Lattice Y}
    {I : FormalInput Lattice Lattice} {J : FormalInput (Site s s) Y}
    (h : InputFoldData P Q I J) (hP : P.proj = (Periods.square s s).proj)
    (hplane : I.fine = Periods.plane)
    {R : ℝ} (hR : 0 ≤ R) (hs : 2*(R+2*(R+1)) < s)
    (hr : KernelRange I.fine Prod.fst Prod.fst R I.ops.root)
    (ha : KernelRange I.fine (I.fine.blockBase I.grid I.coarse) id R I.ops.avg)
    (hc : KernelRange I.fine id id R I.ops.cov)
    {n : ℕ} (φ : Leg (Site s s) Y → Amb n) (t : ℝ) (x : Lattice) :
    FormalInput.pathTrace J φ (P.proj x) t =
      FormalInput.pathTrace I (pullLegs P Q φ) x t := by
  have h₁ := covRadial_data h φ t
  have h₂ := h₁.mul h₁
  have hrange := covRadial_range I (pullLegs P Q φ) t hR hr ha hc
  rw [hplane] at hrange
  have hrange₂ := hrange.mul hrange
  have hd₁ := h₁.diag_exact x fun y he hn => hrange.diag_zero s
    (by linarith) x y (by simpa only [hP] using he) hn
  have hd₂ := h₂.diag_exact x fun y he hn => hrange₂.diag_zero s
    (by linarith) x y (by simpa only [hP] using he) hn
  unfold FormalInput.pathTrace
  rw [hd₁]
  congr 2

end SigmaModel.DriftTorusMatch
