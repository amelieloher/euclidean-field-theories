module

public import SigmaModel.Proofs.Compact.Minimum.Family
public import SigmaModel.Proofs.Compact.Minimum.EnergyBounds

/-!
# Hypotheses of the weighted implicit differentiation theorem for the
conditional minimum, P2:L1053.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {b τ r E : ℝ} {I : Incoming g n}

/-- Fixed grid information used to construct the joint parameter neighborhood. -/
structure ParameterSetup (g : Grid) (φ : ℝ → ℝ) (τ r : ℝ) (I : Incoming g n) where
  τ_pos : 0 < τ
  τ_small : τ < 1
  r_pos : 0 < r
  radius : (n : ℝ) * (2 * r) ≤ τ / 32
  domain : g.CoordinateDomain (n := n) φ I.K τ
  energy_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizedExtension I.U)
    (ambientChart (chart τ))
  Q_nonneg : ∀ Y x, 0 ≤ g.Q φ Y x
  Q_sum : ∀ Y, ∑ x, g.Q φ Y x = 1

theorem family_jointPoint (F : FamilyData g φ b τ I r E)
    (D : ParameterSetup g φ τ r I) (z : FineArray g n) (p : CoarseArray g n)
    (hp : p ∈ parameterDomain g τ) (hz : z ∈ Metric.closedBall 0 (2 * r)) :
    ∃ J : JointPoint g τ φ I (z, p),
      J.V = parameterSpin g τ p hp ∧
      J.T = (F.core (parameterSpin g τ p hp) (parameterSpin_mem g τ p hp)).T := by
  let C := F.core (parameterSpin g τ p hp) (parameterSpin_mem g τ p hp)
  obtain ⟨J⟩ := jointPoint_exists g τ φ I r D.r_pos D.τ_pos D.τ_small D.radius
    D.domain D.Q_nonneg D.Q_sum (z, p) hp hz C.T C.pole_eq
  have hV : J.V = parameterSpin g τ p hp :=
    funext fun Y => Subtype.ext ((J.input_eq Y).symm.trans (parameterSpin_eq g τ p hp Y))
  have hT : J.T = C.T := by
    funext x
    apply Subtype.ext
    rw [← J.pole_eq x, pole_eq g φ I.K p _ (parameterSpin_eq g τ p hp), ← C.pole_eq x]
  exact ⟨J, hV, hT⟩

theorem family_force_smooth (F : FamilyData g φ b τ I r E)
    (D : ParameterSetup g φ τ r I) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jointForce g φ I.K I.U b)
      (Metric.ball 0 (2 * r) ×ˢ parameterDomain g (n := n) τ) := by
  rintro ⟨z, p⟩ ⟨hz, hp⟩
  obtain ⟨J, _, _⟩ := family_jointPoint F D z p hp (Metric.ball_subset_closedBall hz)
  exact (coordinateForce_smooth _ (fun i : g.X × Fin n => (Pi.single i 1, 0))
    (J.smooth g τ b D.τ_small D.energy_smooth)).contDiffWithinAt

theorem family_root_property (F : FamilyData g φ b τ I r E)
    (D : ParameterSetup g φ τ r I) (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) :
    F.root p ∈ Metric.ball 0 r ∧ jointForce g φ I.K I.U b (F.root p, p) = 0 ∧
      ∀ w ∈ Metric.closedBall 0 r, jointForce g φ I.K I.U b (w, p) = 0 → w = F.root p := by
  let C := F.core (parameterSpin g τ p hp) (parameterSpin_mem g τ p hp)
  have he : F.root p = C.z := F.root_eq p hp
  have hroot : F.root p ∈ Metric.ball 0 r := he ▸ C.root_ball
  have hfixed (z : FineArray g n) (hz : z ∈ Metric.closedBall 0 r) :
      jointForce g φ I.K I.U b (z, p) =
        scalarForce (fixedEnergy C.T (g.W φ b I.U (parameterSpin g τ p hp))) z := by
    have hz' : z ∈ Metric.closedBall 0 (2 * r) :=
      Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz).trans (by linarith [D.r_pos]))
    obtain ⟨J, hV, hT⟩ := family_jointPoint F D z p hp hz'
    have hTc : ∀ x, pole g φ I.K p x = (C.T x : Amb n) := by
      intro x
      rw [← hT, ← J.pole_eq x]
    have hzc : ∀ x, ‖tangentArray C.T z x‖ < 1 := by
      intro x
      rw [← hT]
      exact (J.coordinate_bound x).trans_lt (by linarith [D.τ_small])
    exact jointForce_eq_fixed g φ I b p _ C.T (parameterSpin_eq g τ p hp)
      hTc z hzc ((J.smooth g τ b D.τ_small D.energy_smooth).differentiableAt (by simp))
  refine ⟨hroot, ?_, ?_⟩
  · rw [hfixed _ (Metric.ball_subset_closedBall hroot), he]
    funext i
    simp [scalarForce, C.root_critical]
  · intro w hw hzero
    rw [hfixed w hw] at hzero
    rw [he]
    exact C.root_unique_critical w hw hzero

theorem family_root_inverse (F : FamilyData g φ b τ I r E)
    (D : ParameterSetup g φ τ r I) {M c : ℝ}
    (G : MinimumGridData g φ b τ I r E M c) (p : CoarseArray g n)
    (hp : p ∈ parameterDomain g τ) :
    IsUnit (implicitHessian (jointForce g φ I.K I.U b) (F.root p, p)) ∧
      ∀ i j, |(implicitHessian (jointForce g φ I.K I.U b) (F.root p, p))⁻¹ i j| ≤
        M * Real.exp (-c * siteDist (g.index i.1) (g.index j.1)) := by
  let C := F.core (parameterSpin g τ p hp) (parameterSpin_mem g τ p hp)
  have he : F.root p = C.z := F.root_eq p hp
  have hz' : F.root p ∈ Metric.closedBall 0 (2 * r) := by
    rw [he]
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp C.root_ball).le.trans
      (by linarith [D.r_pos]))
  obtain ⟨J, hV, hT⟩ := family_jointPoint F D (F.root p) p hp hz'
  have hTc : ∀ x, pole g φ I.K p x = (C.T x : Amb n) := by
    intro x
    rw [← hT, ← J.pole_eq x]
  have hzc : ∀ x, ‖tangentArray C.T (F.root p) x‖ < 1 := by
    intro x
    rw [← hT]
    exact (J.coordinate_bound x).trans_lt (by linarith [D.τ_small])
  have hh : implicitHessian (jointForce g φ I.K I.U b) (F.root p, p) =
      fixedHessian (fixedEnergy C.T (g.W φ b I.U (parameterSpin g τ p hp))) (F.root p) := by
    ext i j
    exact jointHessian_eq_fixed g φ I b p _ C.T (parameterSpin_eq g τ p hp) hTc
      (F.root p) hzc (J.smooth g τ b D.τ_small D.energy_smooth) i j
  rw [hh, he]
  exact G.inverse _ (parameterSpin_mem g τ p hp) C.T C.pole_eq C.z C.tangent_bound

theorem jointForce_partial_decay (u : JointArray g n)
    (hs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jointEnergy g φ I.K I.U b) u)
    {D η : ℝ}
    (henergy : ∀ m : ℕ, 0 < m → m ≤ 4 → ∀ J : Fin m → JointLabels g n, ∀ i j,
      ‖iteratedFDeriv ℝ m (jointEnergy g φ I.K I.U b) u (implicitDirection ∘ J)‖ ≤
        D * Real.exp (-η * siteDist (jointLabel g (J i)) (jointLabel g (J j))))
    (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) (x : g.X × Fin n) (J : Fin k → JointLabels g n)
    (i j : Fin (k + 1)) :
    |implicitPartial (jointForce g φ I.K I.U b) u x k J| ≤
      D * Real.exp (-η * siteDist
        (jointLabel g ((Fin.cons (Sum.inl x : JointLabels g n) J :
          Fin (k + 1) → JointLabels g n) i))
        (jointLabel g ((Fin.cons (Sum.inl x : JointLabels g n) J :
          Fin (k + 1) → JointLabels g n) j))) := by
  let Js : Fin (k + 1) → JointLabels g n := Fin.snoc J (Sum.inl x)
  let perm : Fin (k + 1) → Fin (k + 1) := Fin.cases (Fin.last k) Fin.castSucc
  have hp (i : Fin (k + 1)) : Js (perm i) =
      (Fin.cons (Sum.inl x : JointLabels g n) J : Fin (k + 1) → JointLabels g n) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Js, perm]
    · simp [Js, perm]
  have he : (implicitDirection ∘ Js) =
      Fin.snoc (implicitDirection ∘ J) (Pi.single x 1, (0 : CoarseArray g n)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Js, implicitDirection]
    · simp [Js, Function.comp_def]
  unfold implicitPartial jointForce
  rw [coordinateForce_deriv _ _ hs, ← he, ← Real.norm_eq_abs, ← hp i, ← hp j]
  exact henergy (k + 1) (by omega) (by omega) Js (perm i) (perm j)

end

end SigmaModel.CompactMinimumTools

