module

public import SigmaModel.Defs.Exp.Step
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-! The affine center used in `DensityTransferSmooth` (L1323–L1333, L1509–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open scoped Matrix

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The mean direction of the parent field is the output spin of its own block. -/
theorem chosen_parent {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (V : Config G' n) (Y : G') :
    X.chosen (fun _ => none) (X.parent V) Y = V Y := by
  have hw : ∑ k ∈ X.g.block, X.g.weight k = 1 := by
    simpa only [Finset.sum_coe_sort] using ObsEnergy.grid_weight_sum hg
  have hm : X.g.mean (fun k => (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) = V Y := by
    calc
      _ = (∑ k ∈ X.g.block, X.g.weight k) • (V Y : Amb n) := by
        unfold StepGrid.mean
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [StepOn.parent]
        rw [LiftFlatScore.blockOf_siteOf hg.lawful X.T X.T' hc Y hk]
      _ = _ := by rw [hw, one_smul]
  simp [StepOn.chosen, hm]

private theorem phys_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (V : E → Config G' n)
    (hV : ∀ Y, ContDiff ℝ r (fun z => (V z Y : Amb n))) (h : RowOf G ⊕ G') :
    ContDiff ℝ r (fun z => X.phys B (X.parent (V z)) (V z) h) := by
  classical
  let D (z : E) := X.quad B (X.parent (V z)) (V z)
  have hi (e : X.edges B) : ContDiff ℝ r (fun z => (D z).grad e) := by
    change ContDiff ℝ r (fun z => X.T.diff (X.parent (V z)) e)
    exact (hV _).sub (hV _)
  have ho (e : X.T'.bondsIn B) : ContDiff ℝ r (fun z => (D z).grad' e) := by
    change ContDiff ℝ r (fun z => X.T'.diff (V z) e)
    exact (hV _).sub (hV _)
  have hX (i : Fin 2 × X.edges B) : ContDiff ℝ r (fun z => (D z).X i) := by
    by_cases h₀ : i.1 = 0
    · simp only [EnergyData.X, h₀, ite_true]
      exact (hi i.2).const_smul (Real.sqrt X.S.c₀)
    · simp only [EnergyData.X, h₀, ite_false]
      exact ContDiff.sum fun e _ => (hi e).const_smul _
  have hζ (e : Fin 2 × X.T'.bondsIn B) : ContDiff ℝ r (fun z => (D z).ζ e) := by
    have hlong (z : E) : ¬ (D z).Long e.2 := by
      unfold EnergyData.Long D StepOn.quad StepOn.energyIn
      simp
    by_cases h₀ : e.1 = 0
    · simp only [EnergyData.ζ, h₀, ite_true, hlong, ite_false]
      exact (ho e.2).const_smul (Real.sqrt X.S.c₀)
    · simp only [EnergyData.ζ, EnergyData.X', h₀, ite_false]
      change ContDiff ℝ r (fun z => (1 : ℝ) •
        ∑ f : X.T'.bondsIn B, X.ker.root' e.2 f • (D z).grad' f)
      exact (ContDiff.sum fun f _ => (ho f).const_smul _).const_smul _
  have hzw (a : (Fin 2 × X.edges B) ⊕ B) : ContDiff ℝ r (fun z => (D z).zw a) := by
    unfold EnergyData.zw
    exact ContDiff.sum fun e _ => (hζ e).const_smul _
  cases h with
  | inl ie =>
    obtain ⟨i, e⟩ := ie
    by_cases he : e ∈ X.edges B
    · simp only [StepOn.phys, he, dite_true]
      exact (hX (i, ⟨e, he⟩)).sub (hzw (.inl (i, ⟨e, he⟩)))
    · simp only [StepOn.phys, he, dite_false]
      exact contDiff_const
  | inr Y =>
    by_cases hY : Y ∈ B
    · simp only [StepOn.phys, hY, dite_true]
      have hz (z : E) : (D z).obs ⟨Y, hY⟩ = 0 := by
        change (V z Y : Amb n) - X.chosen (fun _ => none) (X.parent (V z)) Y = 0
        rw [chosen_parent X hg hc, sub_self]
      simp only [show ∀ z, (X.quad B (X.parent (V z)) (V z)).obs ⟨Y, hY⟩ = 0 from hz,
        zero_sub]
      exact (hzw (.inr ⟨Y, hY⟩)).neg
    · simp only [StepOn.phys, hY, dite_false]
      exact contDiff_const


private theorem tang_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    {f g : E → Amb n} (hf : ContDiff ℝ r f) (hh : ContDiff ℝ r g) :
    ContDiff ℝ r (fun z => tang (f z) (g z)) := by
  unfold tang
  exact hh.sub ((hf.inner ℝ hh).smul hf)

private theorem cutA_smooth {r : ℕ} : ContDiff ℝ r X.cutA := by
  unfold StepOn.cutA Bg.descendingCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

private theorem affine_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (m : Finset (Mark G G')) (η : Config (X.fixed B m) n)
    (V : E → Config G' n)
    (hV : ∀ Y, ContDiff ℝ r (fun z => (V z Y : Amb n))) (h : RowOf G ⊕ G') :
    ContDiff ℝ r (fun z => X.affine ⟨B, m, V z, X.withFixed B m (V z) η⟩ h) := by
  classical
  let q := fun z => X.withFixed B m (V z) η
  have hT (y : G) : ContDiff ℝ r (fun z => (X.parent (V z) y : Amb n)) := hV _
  have hq (y : G) : ContDiff ℝ r (fun z => (q z y : Amb n)) := by
    by_cases hy : y ∈ X.fixed B m
    · simp only [q, StepOn.withFixed, hy, dite_true]
      exact contDiff_const
    · simp only [q, StepOn.withFixed, hy, dite_false]
      exact hT y
  have hc' (y : G) : ContDiff ℝ r (fun z => X.cutA (X.turnSq (V z) (q z) y)) := by
    have hh : ContDiff ℝ r (fun z => ‖(q z y : Amb n) - X.parent (V z) y‖ ^ 2) :=
      ContDiff.norm_sq (𝕜 := ℝ) ((hq y).sub (hT y))
    change ContDiff ℝ r (X.cutA ∘ fun z => ‖(q z y : Amb n) - X.parent (V z) y‖ ^ 2)
    exact (cutA_smooth X (r := r)).comp hh
  change ContDiff ℝ r (fun z => X.phys B (X.parent (V z)) (V z) h +
    ∑ y ∈ X.fixed B m, (X.rowK h y * X.cutA (X.turnSq (V z) (q z) y)) • X.coord (V z) (q z) y)
  exact (phys_smooth X hg hc B V hV h).add (ContDiff.sum fun y _ =>
    (contDiff_const.mul (hc' y)).smul (tang_smooth (hT y) (hq y)))


private theorem tangentMean_smooth {E : Type*} {ι ρ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype ρ] [DecidableEq ι] {r : ℕ}
    (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (T : E → ι → Sph n)
    (F : E → ρ → Amb n)
    (hT : ∀ y, ContDiff ℝ r (fun z => (T z y : Amb n)))
    (hF : ∀ h, ContDiff ℝ r (fun z => F z h)) (x : ι) :
    ContDiff ℝ r (fun z => tangentMean D C (T z) (F z) x) := by
  unfold tangentMean
  have h₁ (y : ι) : ContDiff ℝ r (fun z => ∑ h, D h y • F z h) :=
    ContDiff.sum fun h _ => (hF h).const_smul (D h y)
  have h₂ (y : ι) : ContDiff ℝ r (fun z =>
      C x y • tang (T z y : Amb n) (∑ h, D h y • F z h)) :=
    (tang_smooth (hT y) (h₁ y)).const_smul (C x y)
  exact (tang_smooth (hT x) (ContDiff.sum fun y _ => h₂ y)).neg

/-- The mean at a free site is smooth along any pointwise smooth output curve. -/
theorem mu_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (m : Finset (Mark G G')) (η : Config (X.fixed B m) n)
    (V : E → Config G' n)
    (hV : ∀ Y, ContDiff ℝ r (fun z => (V z Y : Amb n))) (x : X.free B m) :
    ContDiff ℝ r (fun z => X.mu ⟨B, m, V z, X.withFixed B m (V z) η⟩ x) := by
  classical
  have hT (y : G) : ContDiff ℝ r (fun z => (X.parent (V z) y : Amb n)) := hV _
  have ha := affine_smooth X hg hc B m η V hV
  simp only [StepOn.mu, x.property, dite_true]
  exact tangentMean_smooth (X.matD B m) (X.matC B m)
    (fun z y => X.parent (V z) y)
    (fun z h => X.affine ⟨B, m, V z, X.withFixed B m (V z) η⟩ h)
    (fun y => hT y) (fun h => ha h) x

end

end SigmaModel.TransferSmooth

