module

public import SigmaModel.Proofs.Compact.Minimum.Implicit

/-!
# Uniform weighted implicit derivatives of the root, P2:L1053.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

theorem uniform_root_regularity (hImplicit : WeightedImplicitDerivatives.Stmt)
    (n L : ℕ) (D η M c : ℝ) (hD : 0 < D) (hη : 0 < η) (hM : 0 < M) (hc : 0 < c) :
    ∃ Dr cr : ℝ, 0 < Dr ∧ 0 < cr ∧
    ∀ (g : Grid) (φ : ℝ → ℝ) (b τ r E : ℝ) (I : Incoming g n)
      (F : FamilyData g φ b τ I r E) (_P : ParameterSetup g φ τ r I)
      (_G : MinimumGridData g φ b τ I r E M c),
      (∀ Y, (g.block Y).card ≤ (L + 1) ^ 2) →
      (∀ p ∈ parameterDomain g τ, ∀ k : ℕ, 0 < k → k ≤ 4 →
        ∀ J : Fin k → JointLabels g n, ∀ i j,
        ‖iteratedFDeriv ℝ k (jointEnergy g φ I.K I.U b) (F.root p, p)
          (implicitDirection ∘ J)‖ ≤
            D * Real.exp (-η * siteDist (jointLabel g (J i)) (jointLabel g (J j)))) →
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root (parameterDomain g τ) ∧
      ∀ p ∈ parameterDomain g τ, ∀ k : ℕ, 0 < k → k ≤ 3 →
        ∀ J : Fin k → g.Y × Fin n, ∀ j (x : g.X × Fin n),
        |iteratedFDeriv ℝ k F.root p (fun i => Pi.single (J i) 1) x| ≤
          Dr * Real.exp (-cr * siteDist (g.index x.1) (J j).1) := by
  obtain ⟨Dr, cr, hDr, hcr, h⟩ :=
    hImplicit D η M c hD hη hM hc (massBound n L)
      (fun a ha => (by norm_num : (0 : ℝ) < 1).trans_le (massBound_ge_one n L ha))
  refine ⟨Dr, cr, hDr, hcr, ?_⟩
  intro g φ b τ r E I F P G hblock henergy
  let _ := jointMetric g n
  have hmass (a : ℝ) (ha : 0 < a) (i : JointLabels g n) :
      ∑ j : JointLabels g n, Real.exp (-a * dist i j) ≤ massBound n L a := by
    change ∑ j : JointLabels g n, Real.exp (-a * siteDist (jointLabel g i) (jointLabel g j)) ≤ _
    simp only [Bg.PathGeometry.dist_comm (jointLabel g i)]
    exact joint_massBound g n L hblock ha _
  have hF := family_force_smooth F P
  have hroot (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) :=
    family_root_property F P p hp
  have hinv (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) :=
    family_root_inverse F P G p hp
  have hpartial (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ)
      (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) (x : g.X × Fin n)
      (j : Fin k → JointLabels g n) (s t : Fin (k + 1)) :
      |implicitPartial (jointForce g φ I.K I.U b) (F.root p, p) x k j| ≤
        D * Real.exp (-η * dist ((Fin.cons (Sum.inl x) j : Fin (k + 1) → JointLabels g n) s)
          ((Fin.cons (Sum.inl x) j : Fin (k + 1) → JointLabels g n) t)) := by
    have hz := (hroot p hp).1
    have hz' : F.root p ∈ Metric.closedBall 0 (2 * r) :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith [P.r_pos]))
    obtain ⟨J, _, _⟩ := family_jointPoint F P _ p hp hz'
    exact jointForce_partial_decay _ (J.smooth g τ b P.τ_small P.energy_smooth)
      (henergy p hp) k hk hk3 x j s t
  obtain ⟨hs, hder⟩ := h (g.X × Fin n) (g.Y × Fin n) hmass r P.r_pos
    (parameterDomain g τ) (parameterDomain_open g τ) (jointForce g φ I.K I.U b) hF
    F.root hroot hinv hpartial
  refine ⟨hs, ?_⟩
  intro p hp k hk hk3 J j x
  have hwithin := hder p hp k hk hk3 x J 0 j.succ
  change |iteratedFDerivWithin ℝ k F.root (parameterDomain g τ) p
    (fun i => Pi.single (J i) 1) x| ≤
      Dr * Real.exp (-cr * siteDist (g.index x.1) (J j).1) at hwithin
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (parameterDomain_open g τ).uniqueDiffOn
    (((hs p hp).contDiffAt ((parameterDomain_open g τ).mem_nhds hp)).of_le (by simp)) hp] at hwithin
  exact hwithin

end

end SigmaModel.CompactMinimumTools
