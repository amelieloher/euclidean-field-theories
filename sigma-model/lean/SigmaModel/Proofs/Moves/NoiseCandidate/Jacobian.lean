module

public import SigmaModel.Proofs.Moves.NoiseCandidate.Jets
public import SigmaModel.Proofs.Moves.NoiseCandidate.DetSingleRow

/-!
# CompactNoiseCandidate: the area Jacobian of the flow (P2:L1722)

The radial lift of the flow changes one observation only, so its derivative is block triangular
and the area Jacobian is that of the flow of one spin. The fine spins enter only through the
block mean, which lies in the unit ball.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CompactNoiseCandidate

open SigmaModel.MovesMixture

variable {n : ℕ} (hn : 3 ≤ n)

/-- The flow of one spin, with the time and the mean as parameters. -/
noncomputable def flowFamily : SiteFamily (ℝ × Amb n) n where
  g p := spinMap hn p.1 p.2
  G x := flowForm x.1.1 x.1.2 (hat x.2)
  V := {x | x.2 ≠ 0}
  K := Icc (-t₀) t₀ ×ˢ Metric.closedBall 0 1
  isOpen_V := isOpen_ne_fun continuous_snd continuous_const
  smooth := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hu : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : (ℝ × Amb n) × Amb n => hat y.2) x :=
      ContDiffAt.comp (g := (hat : Amb n → Amb n)) (f := fun y : (ℝ × Amb n) × Amb n => y.2) x
        (contDiffAt_hat hx) contDiff_snd.contDiffAt
    have hmem : ((x.1.1, x.1.2), hat x.2) ∈ flowDomain n :=
      mem_flowDomain _ _ ⟨hat x.2, mem_sphere_zero_iff_norm.mpr (norm_hat hx)⟩
    exact ContDiffAt.comp (f := fun y : (ℝ × Amb n) × Amb n => (y.1, hat y.2)) x
      (contDiffOn_flowForm.contDiffAt (isOpen_flowDomain.mem_nhds hmem))
      (contDiff_fst.contDiffAt.prodMk hu)
  compact := isCompact_Icc.prod (isCompact_closedBall _ _)
  spec p _ u hu := ⟨hu, (spinMap_coe hn p.1 p.2 (unitSpin u hu)).symm⟩
  inverse p hp := by
    refine ⟨(-p.1, p.2), ⟨⟨neg_le_neg hp.1.2, ?_⟩, hp.2⟩, (spinMap_symm hn p.1 p.2).symm⟩
    have := neg_le_neg hp.1.1
    rwa [neg_neg] at this

/-- The mean read from the fine part of an ambient configuration. -/
noncomputable def ambMean (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (w : g.X → Amb n) : Amb n :=
  ∑ x, g.Q φ Y x • hat (w x)

theorem differentiableAt_ambMean (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) {w : g.X → Amb n}
    (hw : ∀ x, w x ≠ 0) : DifferentiableAt ℝ (ambMean g φ Y) w := by
  unfold ambMean
  refine DifferentiableAt.fun_sum fun x _ => ?_
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : g.X → Amb n => hat (v x)) w :=
    ContDiffAt.comp (g := (hat : Amb n → Amb n)) (f := fun v : g.X → Amb n => v x) w
      (contDiffAt_hat (hw x)) (contDiff_apply ℝ (Amb n) x).contDiffAt
  exact (h.differentiableAt (by simp)).const_smul (g.Q φ Y x)

/-- The new value of the observation which moves. -/
noncomputable def ambObs (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (η : ℝ)
    (v : g.X ⊕ g.Y → Amb n) : Amb n :=
  (flowFamily hn).lift (η, ambMean g φ Y fun x => v (.inl x)) (v (.inr Y))

theorem radialMap_tri (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (η : ℝ) {v : g.X ⊕ g.Y → Amb n}
    (hv : v ∈ ambientChart (Set.univ : Set (Config (g.X ⊕ g.Y) n))) :
    radialMap (stateMap (tri hn g φ Y η)) v =
      Function.update v (.inr Y) (ambObs hn g φ Y η v) := by
  obtain ⟨h0, -⟩ := hv
  funext w
  have hfix : ∀ u : Amb n, ∀ hu : u ≠ 0, ‖u‖ • (unitSpin u hu : Amb n) = u := by
    intro u hu
    change ‖u‖ • (‖u‖⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  have hex : normalizedExtension (fun q => (stateMap (tri hn g φ Y η) q w : Amb n)) v =
      (stateMap (tri hn g φ Y η) (fun z => unitSpin (v z) (h0 z)) w : Amb n) := by
    rw [normalizedExtension_eq _ h0]
  unfold radialMap
  rw [hex]
  cases w with
  | inl x =>
    rw [Function.update_of_ne (by simp)]
    exact hfix _ (h0 _)
  | inr Z =>
    change ‖v (.inr Z)‖ • (spinMap hn (timeAt g Y η Z)
      (g.mean φ (fun x => unitSpin (v (.inl x)) (h0 (.inl x))) Z)
      (unitSpin (v (.inr Z)) (h0 (.inr Z))) : Amb n) = _
    by_cases hZ : Z = Y
    · subst hZ
      rw [Function.update_self, spinMap_coe]
      have ht : timeAt g Z η Z = η := ite_eq_left rfl
      rw [ht]
      rfl
    · rw [Function.update_of_ne (by simpa using hZ)]
      have ht : timeAt g Y η Z = 0 := ite_eq_right hZ
      rw [ht, spinMap_zero]
      exact hfix _ (h0 _)

/-- The derivative of the new observation: it sees the fine spins and its own old value. -/
theorem hasFDerivAt_ambObs (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (η : ℝ) {v : g.X ⊕ g.Y → Amb n}
    (hv : ∀ w, v w ≠ 0) :
    ∃ d : (g.X ⊕ g.Y → Amb n) →L[ℝ] Amb n, HasFDerivAt (ambObs hn g φ Y η) d v ∧
      ∀ y : Amb n, d (Pi.single (.inr Y) y) =
        fderiv ℝ ((flowFamily hn).lift (η, ambMean g φ Y fun x => v (.inl x)))
          (v (.inr Y)) y := by
  classical
  let F := flowFamily (n := n) hn
  let J : Amb n × Amb n → Amb n := fun p => F.lift (η, p.1) p.2
  let w₀ : g.X → Amb n := fun x => v (.inl x)
  let m₀ := ambMean g φ Y w₀
  let u₀ := v (.inr Y)
  have hu₀ : u₀ ≠ 0 := hv _
  have hJ : DifferentiableAt ℝ J (m₀, u₀) := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) F.G ((η, m₀), u₀) :=
      F.smooth.contDiffAt (F.isOpen_V.mem_nhds hu₀)
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Amb n × Amb n => ((η, p.1), p.2)) (m₀, u₀) :=
      (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) J (m₀, u₀) :=
      (contDiffAt_snd.norm ℝ hu₀).smul
        (h1.comp (m₀, u₀) (f := fun p : Amb n × Amb n => ((η, p.1), p.2)) h2)
    exact h3.differentiableAt (by simp)
  let res : (g.X ⊕ g.Y → Amb n) →L[ℝ] (g.X → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (Sum.inl x)
  let pr : (g.X ⊕ g.Y → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj (R := ℝ) (Sum.inr Y)
  have hm : HasFDerivAt (ambMean g φ Y) (fderiv ℝ (ambMean g φ Y) w₀) w₀ :=
    (differentiableAt_ambMean g φ Y fun x => hv _).hasFDerivAt
  have hin : HasFDerivAt (fun v => (ambMean g φ Y (res v), pr v))
      (((fderiv ℝ (ambMean g φ Y) w₀).comp res).prod pr) v :=
    (hm.comp v (f := res) res.hasFDerivAt).prodMk pr.hasFDerivAt
  refine ⟨(fderiv ℝ J (m₀, u₀)).comp (((fderiv ℝ (ambMean g φ Y) w₀).comp res).prod pr),
    hJ.hasFDerivAt.comp v (f := fun v => (ambMean g φ Y (res v), pr v)) hin, fun y => ?_⟩
  have hres : res (Pi.single (.inr Y) y) = 0 := by
    funext x
    exact Pi.single_eq_of_ne (M := fun _ : g.X ⊕ g.Y => Amb n)
      (Sum.inl_ne_inr : (Sum.inl x : g.X ⊕ g.Y) ≠ Sum.inr Y) y
  have hpr : pr (Pi.single (.inr Y) y) = y := Pi.single_eq_same _ _
  have hD : HasFDerivAt (F.lift (η, m₀))
      ((fderiv ℝ J (m₀, u₀)).comp (ContinuousLinearMap.inr ℝ (Amb n) (Amb n))) u₀ := by
    have hi : HasFDerivAt (fun u : Amb n => (m₀, u))
        (ContinuousLinearMap.inr ℝ (Amb n) (Amb n)) u₀ := hasFDerivAt_prodMk_right m₀ u₀
    exact hJ.hasFDerivAt.comp u₀ (f := fun u : Amb n => (m₀, u)) hi
  change fderiv ℝ J (m₀, u₀) (fderiv ℝ (ambMean g φ Y) w₀ (res (Pi.single (.inr Y) y)),
    pr (Pi.single (.inr Y) y)) = fderiv ℝ (F.lift (η, m₀)) u₀ y
  rw [hres, hpr, map_zero, hD.fderiv]
  rfl

theorem contDiffOn_radialMap_tri (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (η : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialMap (stateMap (tri hn g φ Y η)))
      (ambientChart Set.univ) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v : g.X ⊕ g.Y → Amb n => Function.update v (.inr Y) (ambObs hn g φ Y η v))
      (ambientChart (Set.univ : Set (Config (g.X ⊕ g.Y) n))) := by
    refine contDiffOn_pi.mpr fun w v hv => ContDiffAt.contDiffWithinAt ?_
    by_cases hw : w = .inr Y
    · subst hw
      simp only [Function.update_self]
      obtain ⟨h0, -⟩ := hv
      have hmean : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun v : g.X ⊕ g.Y → Amb n => ambMean g φ Y fun x => v (.inl x)) v := by
        unfold ambMean
        refine ContDiffAt.sum fun x _ => ?_
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : g.X ⊕ g.Y → Amb n => hat (v (.inl x))) v :=
          ContDiffAt.comp (g := (hat : Amb n → Amb n))
            (f := fun v : g.X ⊕ g.Y → Amb n => v (.inl x)) v (contDiffAt_hat (h0 _))
            (contDiff_apply ℝ (Amb n) _).contDiffAt
        exact h1.const_smul (g.Q φ Y x)
      have hobs : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : g.X ⊕ g.Y → Amb n => v (.inr Y)) v :=
        (contDiff_apply ℝ (Amb n) _).contDiffAt
      have hG : ContDiffAt ℝ (⊤ : ℕ∞) (flowFamily (n := n) hn).G
          ((η, ambMean g φ Y fun x => v (.inl x)), v (.inr Y)) :=
        (flowFamily hn).smooth.contDiffAt ((flowFamily hn).isOpen_V.mem_nhds (h0 _))
      exact (hobs.norm ℝ (h0 _)).smul
        (hG.comp v (f := fun v : g.X ⊕ g.Y → Amb n =>
          ((η, ambMean g φ Y fun x => v (.inl x)), v (.inr Y)))
          ((contDiffAt_const.prodMk hmean).prodMk hobs))
    · simp only [Function.update_of_ne hw]
      exact (contDiff_apply ℝ (Amb n) w).contDiffAt
  exact h.congr fun v hv => radialMap_tri hn g φ Y η hv

/-- The area Jacobian is that of the flow of the one observation which moves. -/
theorem areaJac_tri (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (η : ℝ) (q : Config (g.X ⊕ g.Y) n) :
    areaJac (stateMap (tri hn g φ Y η)) q =
      |LinearMap.det (fderiv ℝ ((flowFamily hn).lift (η, g.mean φ (fun x => q (.inl x)) Y))
        (q (.inr Y) : Amb n)).toLinearMap| := by
  classical
  have hv := coe_mem_ambientChart q
  obtain ⟨d, hd, hdiag⟩ := hasFDerivAt_ambObs hn g φ Y η (v := fun w => (q w : Amb n))
    fun w => spin_ne (q w)
  have hmean : ambMean g φ Y (fun x => (q (.inl x) : Amb n)) =
      g.mean φ (fun x => q (.inl x)) Y :=
    Finset.sum_congr rfl fun x _ => by rw [hat_coe]
  have hev : radialMap (stateMap (tri hn g φ Y η)) =ᶠ[nhds fun w => (q w : Amb n)]
      fun v => Function.update v (.inr Y) (ambObs hn g φ Y η v) :=
    Filter.eventually_of_mem (isOpen_ambientChart_univ'.mem_nhds hv) fun v hv =>
      radialMap_tri hn g φ Y η hv
  let A : (g.X ⊕ g.Y → Amb n) →L[ℝ] (g.X ⊕ g.Y → Amb n) :=
    ContinuousLinearMap.pi fun w =>
      if w = .inr Y then d else ContinuousLinearMap.proj (R := ℝ) w
  have hA : HasFDerivAt
      (fun v : g.X ⊕ g.Y → Amb n => Function.update v (.inr Y) (ambObs hn g φ Y η v)) A
      (fun w : g.X ⊕ g.Y => (q w : Amb n)) := by
    refine hasFDerivAt_pi.mpr fun w => ?_
    by_cases hw : w = .inr Y
    · subst hw
      simp only [Function.update_self, ite_true]
      exact hd
    · simp only [Function.update_of_ne hw, ite_eq_right hw]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.X ⊕ g.Y => Amb n) w).hasFDerivAt
  unfold areaJac
  rw [hev.fderiv_eq, hA.fderiv]
  congr 1
  refine det_single_row (.inr Y) A.toLinearMap _ (fun h w hw => ?_) (fun y => ?_)
  · change (if w = .inr Y then d else ContinuousLinearMap.proj (R := ℝ) w) h = h w
    rw [ite_eq_right hw]
    rfl
  · change (if (Sum.inr Y : g.X ⊕ g.Y) = .inr Y then d
      else ContinuousLinearMap.proj (R := ℝ) (Sum.inr Y)) (Pi.single (.inr Y) y) = _
    rw [ite_eq_left rfl, hdiag, hmean]
    rfl

/-- Area Jacobians from both sides, uniformly in the grid. -/
theorem exists_areaJac_bound :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (φ : ℝ → ℝ), IsBump φ → ∀ (g : Grid), g.Legal → 10 ≤ g.L →
      ∀ (Y : g.Y) (η : ℝ), |η| ≤ t₀ → ∀ q : Config (g.X ⊕ g.Y) n,
      A⁻¹ ≤ areaJac (stateMap (tri hn g φ Y η)) q ∧
        areaJac (stateMap (tri hn g φ Y η)) q ≤ A := by
  obtain ⟨C, hC, h⟩ := (flowFamily (n := n) hn).exists_det_bounds
  refine ⟨C, hC, fun φ hφ g hg hL Y η hη q => ?_⟩
  rw [areaJac_tri]
  refine h (η, g.mean φ (fun x => q (.inl x)) Y) ⟨abs_le.mp hη, ?_⟩ (q (.inr Y))
  exact mem_closedBall_zero_iff.mpr (norm_mean_le hφ hg hL _ _)

end SigmaModel.CompactNoiseCandidate
