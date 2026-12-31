module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
public import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-! # MarkedJet: smoothness at fixed input spins (L1566–L1577) -/

public section

namespace SigmaModel.MarkedJets

open Filter ObsJets NormedSpace
open scoped Topology Matrix

theorem rotation_smooth {G : Type} {n m r : ℕ}
    (A : Fin m → G → Skew n) (V : Config G n) (x : G) :
    ContDiff ℝ r (fun z : Fin m → ℝ => (rotateSpins A z V x : Amb n)) := by
  simp only [rotateSpins_ambient]
  have h : ContDiff ℝ r (fun z : Fin m → ℝ => ∑ j, z j • matrixEnd n (A j x)) := by
    fun_prop
  have he : ContDiff ℝ r (exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  exact (he.comp h).clm_apply contDiff_const

theorem cutoff_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (a b : ℝ) {f : E → ℝ} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun z => Bg.descendingCutoff a b (f z)) := by
  unfold Bg.descendingCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hf.sub contDiff_const).div_const _))

theorem chart_factor_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (a b : ℝ) (q : Sph n) (T : E → Sph n) (z : E)
    (hT : ContDiff ℝ r fun w => (T w : Amb n))
    (hab : a < b) (hb : b < 2) :
    ContDiffAt ℝ r (fun w => Bg.descendingCutoff a b (‖(q : Amb n) - T w‖ ^ 2) *
      (inner ℝ (T w : Amb n) (q : Amb n))⁻¹) z := by
  have hdist : ContDiff ℝ r (fun w => ‖(q : Amb n) - T w‖ ^ 2) :=
    (contDiff_const.sub hT).norm_sq ℝ
  have hinner : ContDiff ℝ r (fun w => inner ℝ (T w : Amb n) (q : Amb n)) :=
    hT.inner ℝ contDiff_const
  by_cases hi : inner ℝ (T z : Amb n) (q : Amb n) = 0
  · have hd : ‖(q : Amb n) - T z‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℝ), real_inner_comm, hi]
      norm_num
    have hlt : b < ‖(q : Amb n) - T z‖ ^ 2 := by rwa [hd]
    have hev : ∀ᶠ w in 𝓝 z, b < ‖(q : Amb n) - T w‖ ^ 2 :=
      hdist.continuous.continuousAt.eventually (lt_mem_nhds hlt)
    apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
    filter_upwards [hev] with w hw
    have harg : 1 ≤ (‖(q : Amb n) - T w‖ ^ 2 - a) / (b - a) :=
      (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)
    simp [Bg.descendingCutoff, Real.smoothTransition.one_of_one_le harg]
  · exact (cutoff_smooth a b hdist).contDiffAt.mul (hinner.contDiffAt.inv hi)

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n m r : ℕ} (X : StepOn 𝕜 n G G') (A : Fin m → G' → Skew n) (V : Config G' n)

theorem chosen_parent {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (Y : G') :
    X.chosen (fun _ => none) (X.parent V) Y = (V Y : Amb n) := by
  have hsite (k : Lattice) (hk : k ∈ X.g.block) :
      X.T.blockOf X.g X.T' (X.T.siteOf X.g X.T' Y k) = Y := by
    let x := X.T.siteOf X.g X.T' Y k
    have he : X.T.proj (X.T.lift x - (X.g.mat *ᵥ X.T'.lift Y + k)) = 0 := by
      rw [map_sub, X.T.proj_lift]
      exact sub_self x
    obtain ⟨p, hp, hpeq⟩ := (hT _).mp he
    have hx : X.T.lift x = k + X.g.mat *ᵥ (X.T'.lift Y + p) := by
      rw [Matrix.mulVec_add, ← hpeq]
      abel
    change X.T'.proj (X.g.index (X.T.lift x)) = Y
    rw [hx, hg.lawful.index_add, (ObsFold.mem_block hg.lawful k).mp hk, zero_add,
      map_add, X.T'.proj_lift, hp, add_zero]
  have hm : X.g.mean (fun k => (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) =
      (V Y : Amb n) := by
    unfold StepGrid.mean
    calc
      _ = ∑ k ∈ X.g.block, X.g.weight k • (V Y : Amb n) := by
        apply Finset.sum_congr rfl
        intro k hk
        change X.g.weight k • (V (X.T.blockOf X.g X.T'
          (X.T.siteOf X.g X.T' Y k)) : Amb n) = _
        rw [hsite k hk]
      _ = (V Y : Amb n) := by
        rw [← Finset.sum_smul]
        have hsum : ∑ k ∈ X.g.block, X.g.weight k = 1 := by
          simp only [StepGrid.weight, ← Finset.sum_div]
          exact div_self hg.mass_pos.ne'
        rw [hsum, one_smul]
  simp [StepOn.chosen, hm]

theorem energy_carry_smooth (B : Finset G') (q : (Fin m → ℝ) → Config G n)
    (d : (Fin m → ℝ) → G' → Amb n) (h : (Fin 2 × X.edges B) ⊕ B) :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.energyIn B false (q z) (rotateSpins A z V) (d z)).zw h) := by
  classical
  unfold EnergyData.zw EnergyData.ζ EnergyData.Long EnergyData.X'
  simp only [StepOn.energyIn, Bool.false_eq_true, false_and, ite_false]
  unfold Periods.diff
  apply ContDiff.sum
  intro j hj
  apply ContDiff.const_smul
  split
  · exact ((rotation_smooth A V _).sub (rotation_smooth A V _)).const_smul _
  · simp only [one_smul]
    apply ContDiff.sum
    intro k hk
    exact ((rotation_smooth A V _).sub (rotation_smooth A V _)).const_smul _

theorem phys_parent_smooth {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (B : Finset G') (h : RowOf G ⊕ G') :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      X.phys B (X.parent (rotateSpins A z V)) (rotateSpins A z V) h) := by
  classical
  have hcarry (h : (Fin 2 × X.edges B) ⊕ B) := energy_carry_smooth (r := r) X A V B
    (fun z => X.parent (rotateSpins A z V))
    (fun z => X.chosen (fun _ => none) (X.parent (rotateSpins A z V))) h
  have hp (x : G) : ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.parent (rotateSpins A z V) x : Amb n)) := rotation_smooth A V _
  cases h with
  | inl h =>
    obtain ⟨i, e⟩ := h
    by_cases he : e ∈ X.edges B
    · simp only [StepOn.phys, dite_eq_left he]
      apply ContDiff.sub _ (hcarry (Sum.inl (i, ⟨e, he⟩)))
      simp only [StepOn.quad, EnergyData.X, StepOn.energyIn]
      by_cases hi : i = 0
      · simp only [hi, ite_true]
        exact ((hp _).sub (hp _)).const_smul _
      · simp only [hi, ite_false]
        apply ContDiff.sum
        intro f hf
        exact ((hp _).sub (hp _)).const_smul _
    · simp only [StepOn.phys, dite_eq_right he]
      exact contDiff_const
  | inr Y =>
    by_cases hY : Y ∈ B
    · simp only [StepOn.phys, dite_eq_left hY]
      apply ContDiff.sub _ (hcarry (Sum.inr ⟨Y, hY⟩))
      simp only [StepOn.quad, StepOn.energyIn]
      simp only [chosen_parent X _ hg hT, sub_self]
      exact contDiff_const
    · simp only [StepOn.phys, dite_eq_right hY]
      exact contDiff_const

theorem coord_smooth (q : Config G n) (x : G) :
    ContDiff ℝ r (fun z : Fin m → ℝ => X.coord (rotateSpins A z V) q x) := by
  unfold StepOn.coord tang
  have hp : ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.parent (rotateSpins A z V) x : Amb n)) := rotation_smooth A V _
  exact contDiff_const.sub ((hp.inner ℝ contDiff_const).smul hp)

theorem turn_smooth (q : Config G n) (x : G) :
    ContDiff ℝ r (fun z : Fin m → ℝ => X.turnSq (rotateSpins A z V) q x) :=
  (contDiff_const.sub (rotation_smooth A V _)).norm_sq ℝ

theorem affine_smooth {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (s : StepState n G G') (h : RowOf G ⊕ G') :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      X.affine {s with V := rotateSpins A z V} h) := by
  unfold StepOn.affine
  apply ContDiff.add (phys_parent_smooth X A V hg hT s.B h)
  change ContDiff ℝ r (fun z : Fin m → ℝ => ∑ x ∈ X.fixed s.B s.m,
    (X.rowK h x * X.cutA (X.turnSq (rotateSpins A z V) s.q x)) •
      X.coord (rotateSpins A z V) s.q x)
  apply ContDiff.sum
  intro x hx
  unfold StepOn.cutA
  exact (contDiff_const.mul
    (cutoff_smooth (r := r) _ _ (turn_smooth X A V s.q x))).smul
    (coord_smooth X A V s.q x)

theorem mu_smooth {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (s : StepState n G G') (x : G) :
    ContDiff ℝ r (fun z : Fin m → ℝ => X.mu {s with V := rotateSpins A z V} x) := by
  classical
  have hp (y : G) : ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.parent (rotateSpins A z V) y : Amb n)) := rotation_smooth A V _
  unfold StepOn.mu
  by_cases hx : x ∈ X.free s.B s.m
  · simp only [dite_eq_left hx, tangentMean, StepOn.matC, StepOn.matD]
    apply ContDiff.neg
    have ht (y : G) (f : (Fin m → ℝ) → Amb n) (hf : ContDiff ℝ r f) :
        ContDiff ℝ r (fun z => tang (X.parent (rotateSpins A z V) y) (f z)) := by
      unfold tang
      exact hf.sub (((hp y).inner ℝ hf).smul (hp y))
    apply ht
    change ContDiff ℝ r (fun z : Fin m → ℝ => ∑ y : X.free s.B s.m,
      X.covK s.B s.m x y • tang (X.parent (rotateSpins A z V) y : Amb n)
        (∑ h : X.rows s.B s.m, X.rowK h y • X.affine {s with V := rotateSpins A z V} h))
    apply ContDiff.sum
    intro y hy
    apply ContDiff.const_smul
    apply ht
    apply ContDiff.sum
    intro h hh
    exact (affine_smooth X A V hg hT s h).const_smul _
  · simp only [dite_eq_right hx]
    exact contDiff_const

theorem affineAt_smooth {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (s : StepState n G G')
    (f : (Fin m → ℝ) → G → Amb n) (hf : ∀ x, ContDiff ℝ r (fun z => f z x))
    (h : RowOf G ⊕ G') :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      X.affineAt {s with V := rotateSpins A z V} (f z) h) := by
  change ContDiff ℝ r (fun z : Fin m → ℝ =>
    (∑ x ∈ X.free s.B s.m, X.rowK h x • f z x) +
      X.affine {s with V := rotateSpins A z V} h)
  exact (ContDiff.sum fun x _ => (hf x).const_smul _).add
    (affine_smooth X A V hg hT s h)

theorem output_root_smooth (B : Finset G') (q : Config G n) (d : G' → Amb n)
    (j : Fin 2 × X.T'.bondsIn B) :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.energyIn B false q (rotateSpins A z V) d).X' j) := by
  classical
  unfold EnergyData.X'
  simp only [StepOn.energyIn]
  by_cases hj : j.1 = 0
  · simp only [hj, ite_true, Periods.diff]
    exact ((rotation_smooth A V _).sub (rotation_smooth A V _)).const_smul _
  · simp only [hj, ite_false, Periods.diff]
    apply ContDiff.sum
    intro f hf
    exact ((rotation_smooth A V _).sub (rotation_smooth A V _)).const_smul _

theorem output_zeta_smooth (B : Finset G') (q : Config G n) (d : G' → Amb n)
    (j : Fin 2 × X.T'.bondsIn B) :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.energyIn B false q (rotateSpins A z V) d).ζ j) := by
  classical
  unfold EnergyData.ζ EnergyData.Long
  simp only [StepOn.energyIn, Bool.false_eq_true, false_and, ite_false]
  split
  · unfold Periods.diff
    exact ((rotation_smooth A V _).sub (rotation_smooth A V _)).const_smul _
  · simp only [one_smul]
    exact output_root_smooth X A V B q d j

theorem fine_energy_smooth (B : Finset G') (q : Config G n) (d : G' → Amb n)
    (e : X.edges B) :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.energyIn B false q (rotateSpins A z V) d).F e) := by
  classical
  let D := fun z : Fin m → ℝ => X.energyIn B false q (rotateSpins A z V) d
  have hcarry (h : (Fin 2 × X.edges B) ⊕ B) : ContDiff ℝ r (fun z => (D z).zw h) :=
    energy_carry_smooth X A V B (fun _ => q) (fun _ => d) h
  have hX (i : Fin 2) : ContDiff ℝ r (fun z => (D z).X (i, e)) := by
    simp only [D, EnergyData.X, StepOn.energyIn]
    exact contDiff_const
  change ContDiff ℝ r (fun z => (D z).F e)
  unfold EnergyData.F
  apply ContDiff.add
  · apply ContDiff.sub
    · simp only [D, StepOn.energyIn, EnergyData.X]
      exact contDiff_const
    · exact ContDiff.sum fun i _ => (hcarry _).inner ℝ (hX i)
  · exact (ContDiff.sum fun i _ => (hcarry (Sum.inl (i, e))).norm_sq ℝ).div_const _

theorem block_energy_smooth (B : Finset G') (q : Config G n) (d : G' → Amb n)
    (Y : B) :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.energyIn B false q (rotateSpins A z V) d).B Y) := by
  unfold EnergyData.B
  exact (((rotation_smooth A V Y).sub contDiff_const).sub
    (energy_carry_smooth X A V B (fun _ => q) (fun _ => d) (.inr Y))).norm_sq ℝ
    |>.div_const _

theorem normal_energy_smooth (B : Finset G') (q : Config G n) (d : G' → Amb n)
    (h : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.energyIn B false q (rotateSpins A z V) d).N h) := by
  unfold EnergyData.N EnergyData.Nζ
  apply ContDiff.div_const
  apply ContDiff.norm_sq ℝ
  exact ContDiff.sum fun j _ => (output_zeta_smooth X A V B q d j).const_smul _

theorem U_energy_smooth (B : Finset G') (q : Config G n) (d : G' → Amb n)
    (f : X.T'.bondsIn B) :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.energyIn B false q (rotateSpins A z V) d).U f) := by
  unfold EnergyData.U
  apply ContDiff.sum
  intro i hi
  apply ContDiff.inner ℝ (output_zeta_smooth X A V B q d (i, f))
  apply ContDiff.sub _ (output_root_smooth X A V B q d (i, f))
  apply ContDiff.add
  · simp only [EnergyData.X, StepOn.energyIn]
    exact contDiff_const
  · apply ContDiff.sum
    intro Y hY
    exact ((rotation_smooth A V Y).sub contDiff_const).const_smul _

theorem Z_energy_smooth (B : Finset G') (q : Config G n) (d : G' → Amb n)
    (f : X.T'.bondsIn B) :
    ContDiff ℝ r (fun z : Fin m → ℝ =>
      (X.energyIn B false q (rotateSpins A z V) d).Z f) := by
  unfold EnergyData.Z
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  apply ContDiff.inner ℝ (output_zeta_smooth X A V B q d (i, f))
  apply ContDiff.sub
  · apply ContDiff.sub (output_zeta_smooth X A V B q d (i, f))
    apply ContDiff.sum
    intro ρ hρ
    exact (energy_carry_smooth X A V B (fun _ => q) (fun _ => d) ρ).const_smul _
  · apply ContDiff.sum
    intro h hh
    apply ContDiff.const_smul
    unfold EnergyData.Nζ
    exact ContDiff.sum fun j _ => (output_zeta_smooth X A V B q d j).const_smul _

theorem within_smooth (s : StepState n G G') (t : ℝ) (a : Lattice)
    (f : (Fin m → ℝ) → ℝ) (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun z => X.within s.m t a (f z)) := by
  unfold StepOn.within
  by_cases h : X.Near s.m t a
  · simpa only [ite_eq_left h] using hf
  · simp only [ite_eq_right h]
    exact contDiff_const

open Classical in
theorem selected_square_smooth {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (s : StepState n G G') (h : RowOf G ⊕ G') :
    ContDiff ℝ r (fun z : Fin m → ℝ => if h ∈ X.rows s.B s.m then
      ‖X.affineAt {s with V := rotateSpins A z V} (X.coord (rotateSpins A z V) s.q) h‖ ^ 2 /
        2 else 0) := by
  classical
  by_cases hh : h ∈ X.rows s.B s.m
  · simp only [ite_eq_left hh]
    exact ((affineAt_smooth X A V hg hT s _
      (coord_smooth X A V s.q) h).norm_sq ℝ).div_const _
  · simp only [ite_eq_right hh]
    exact contDiff_const

theorem assigned_smooth {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (s : StepState n G G') (a : G' → Option Lattice)
    (hm : ¬ hasOutput s.m) :
    ContDiff ℝ r (fun z : Fin m → ℝ => X.assigned {s with V := rotateSpins A z V} a) := by
  classical
  let D := fun z : Fin m → ℝ => X.energyIn s.B false s.q (rotateSpins A z V) (X.chosen a s.q)
  let sel := fun z : Fin m → ℝ => fun h : RowOf G ⊕ G' =>
    if h ∈ X.rows s.B s.m then
      ‖X.affineAt {s with V := rotateSpins A z V} (X.coord (rotateSpins A z V) s.q) h‖ ^ 2 /
        2 else 0
  have hsel (h : RowOf G ⊕ G') : ContDiff ℝ r (fun z => sel z h) :=
    selected_square_smooth X A V hg hT s h
  unfold StepOn.assigned
  dsimp only
  simp only [decide_eq_false hm]
  change ContDiff ℝ r (fun z : Fin m → ℝ =>
    (∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
      ((D z).F e - ∑ i, sel z (.inl (i, e)))) +
    (∑ Y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift Y))
      ((D z).B Y - sel z (.inr Y))) +
    (∑ f : X.T'.bondsIn s.B, X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
      ((D z).C f + (D z).U f + (D z).Z f + ∑ i, (D z).N (.inl (i, f)))) +
    (∑ Y : X.T'.plaquettesIn s.B, X.within s.m 5 (X.g.plaquettePlace (X.T'.lift Y.1))
      ((D z).N (.inr Y))) +
    ∑ h ∈ X.rows s.B s.m, X.within s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))
      (X.rowStat {s with V := rotateSpins A z V} h))
  apply ContDiff.add
  · apply ContDiff.add
    · apply ContDiff.add
      · apply ContDiff.add
        · apply ContDiff.sum
          intro e he
          apply within_smooth
          exact (fine_energy_smooth X A V s.B s.q (X.chosen a s.q) e).sub
            (ContDiff.sum fun i _ => hsel (.inl (i, e)))
        · apply ContDiff.sum
          intro Y hY
          apply within_smooth
          exact (block_energy_smooth X A V s.B s.q (X.chosen a s.q) Y).sub (hsel (.inr Y))
      · apply ContDiff.sum
        intro f hf
        apply within_smooth
        apply ContDiff.add
        · apply ContDiff.add
          · apply ContDiff.add
            · simp only [D, EnergyData.C, EnergyData.Long, StepOn.energyIn, Bool.false_eq_true,
                false_and, ite_false]
              exact contDiff_const
            · exact U_energy_smooth X A V s.B s.q (X.chosen a s.q) f
          · exact Z_energy_smooth X A V s.B s.q (X.chosen a s.q) f
        · exact ContDiff.sum fun i _ =>
            normal_energy_smooth X A V s.B s.q (X.chosen a s.q) (.inl (i, f))
    · apply ContDiff.sum
      intro Y hY
      apply within_smooth
      exact normal_energy_smooth X A V s.B s.q (X.chosen a s.q) (.inr Y)
  · apply ContDiff.sum
    intro h hh
    apply within_smooth
    unfold StepOn.rowStat StepOn.resid
    exact ((affineAt_smooth X A V hg hT s _
      (mu_smooth X A V hg hT s) h).norm_sq ℝ).div_const _

theorem markTests_smooth (s : StepState n G G') (act : Finset (EdgeOf G))
    (a : G' → Option Lattice) (hm : ¬ hasOutput s.m) :
    ContDiff ℝ r (fun z : Fin m → ℝ => X.markTests {s with V := rotateSpins A z V} act a) := by
  classical
  unfold StepOn.markTests
  dsimp only
  have hno (f : EdgeOf G') : Sum.inr (Sum.inr f) ∉ s.m := fun h => hm ⟨f, h⟩
  simp only [hno, false_and, ite_false, Finset.prod_const_one, mul_one]
  apply ContDiff.mul
  · simp only [StepOn.profile, Sum.elim_inl]
    change ContDiff ℝ r (fun _ : Fin m → ℝ =>
      ∏ e ∈ (X.edges s.B).filter (fun e => X.Near s.m 14 (X.T.bondPlace e)),
        if Sum.inl e ∈ s.m then
          (1 - Bg.descendingCutoff ((X.u / 4) ^ 2) ((X.u / 2) ^ 2) (‖X.T.diff s.q e‖ ^ 2)) *
            (if e ∈ act ↔ X.u < ‖X.T.diff s.q e‖ then 1 else 0)
        else Bg.descendingCutoff ((X.u / 4) ^ 2) ((X.u / 2) ^ 2) (‖X.T.diff s.q e‖ ^ 2))
    exact contDiff_const
  · change ContDiff ℝ r (fun z : Fin m → ℝ =>
      ∏ Y ∈ s.B.filter (fun Y => X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))),
        (if Sum.inr (Sum.inl Y) ∈ s.m then
          1 - X.profile s.q (rotateSpins A z V) (X.chosen a s.q) (.inr Y)
        else X.profile s.q (rotateSpins A z V) (X.chosen a s.q) (.inr Y)) *
          X.choiceWeight a s.q Y)
    apply contDiff_prod
    intro Y hY
    apply ContDiff.mul _ contDiff_const
    have hp : ContDiff ℝ r (fun z : Fin m → ℝ =>
        X.profile s.q (rotateSpins A z V) (X.chosen a s.q) (.inr Y)) := by
      simp only [StepOn.profile, Sum.elim_inr]
      exact cutoff_smooth _ _ (((rotation_smooth A V Y).sub contDiff_const).norm_sq ℝ)
    by_cases hy : Sum.inr (Sum.inl Y) ∈ s.m
    · simp only [ite_eq_left hy]
      exact contDiff_const.sub hp
    · simp only [ite_eq_right hy]
      exact hp

/-- On the branch without output marks, the compulsory factor is smooth at fixed input spins.
The size of the first chart cutoff ensures smoothness even at orthogonal spins. -/
theorem marked_smooth {C : ℕ → ℝ} (hg : X.g.IsRegular C)
    (hT : X.T.IsCoarse X.g X.T') (s : StepState n G G') (act : Finset (EdgeOf G))
    (a : G' → Option Lattice) (hm : ¬ hasOutput s.m)
    (ha : 0 < X.Kc * X.u) (hb : (2 * X.Kc * X.u) ^ 2 < 2) (z : Fin m → ℝ) :
    ContDiffAt ℝ r (fun w : Fin m → ℝ =>
      X.marked {s with V := rotateSpins A w V} act a) z := by
  classical
  unfold StepOn.marked
  dsimp only
  change ContDiffAt ℝ r (fun w : Fin m → ℝ =>
    (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card *
      Real.exp (-X.b * X.assigned {s with V := rotateSpins A w V} a -
        ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
        ∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
          (X.nu s.B s.m x - X.nuFree n (X.T.lift x))) *
    X.markTests {s with V := rotateSpins A w V} act a *
    (∏ x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 14 (X.T.sitePlace x)),
      X.cutA (X.turnSq (rotateSpins A w V) s.q x) *
        (inner ℝ (X.parent (rotateSpins A w V) x : Amb n) (s.q x))⁻¹) *
    ∏ x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 20 (X.T.sitePlace x)),
      X.cutB (X.turnSq (rotateSpins A w V) s.q x)) z
  apply ContDiffAt.mul
  · apply ContDiffAt.mul
    · apply ContDiffAt.mul _ (markTests_smooth X A V s act a hm).contDiffAt
      apply ContDiffAt.mul contDiffAt_const
      apply ContDiff.contDiffAt
      apply Real.contDiff_exp.comp
      exact ((contDiff_const.mul (assigned_smooth X A V hg hT s a hm)).sub
        contDiff_const).add contDiff_const
    · apply contDiffAt_prod
      intro x hx
      exact chart_factor_smooth _ _ (s.q x)
        (fun w => X.parent (rotateSpins A w V) x) z (rotation_smooth A V _)
        (by nlinarith [sq_pos_of_pos ha]) hb
  · apply contDiffAt_prod
    intro x hx
    exact (cutoff_smooth _ _ (turn_smooth X A V s.q x)).contDiffAt

/-- The empty pattern has unit compulsory factor (L1437–L1444). -/
theorem marked_empty (s : StepState n G G') (act : Finset (EdgeOf G))
    (a : G' → Option Lattice) (hm : s.m = ∅) : X.marked s act a = 1 := by
  classical
  have hn (t : ℝ) (x : Lattice) : ¬ X.Near s.m t x := by
    simp [StepOn.Near, IsNear, hm]
  have hfix : X.fixed s.B s.m = ∅ := by
    simp [StepOn.fixed, hm, StepOn.Near, IsNear]
  have hw (t : ℝ) (x : Lattice) (v : ℝ) : X.within s.m t x v = 0 := by
    simp [StepOn.within, hn]
  have ha : X.assigned s a = 0 := by
    simp [StepOn.assigned, hw]
  have ht : X.markTests s act a = 1 := by
    simp [StepOn.markTests, StepOn.Near, IsNear, hm]
  simp [StepOn.marked, hfix, ha, hw, ht, hn]

theorem marked_empty_jet (s : StepState n G G') (act : Finset (EdgeOf G))
    (a : G' → Option Lattice) (hm : s.m = ∅) :
    JetAt 8 X.u' (fun V => X.marked {s with V := V} act a) s.V 1 := by
  have he (j : ℕ) (R : Fin j → G' → Skew n) :
      (fun z : Fin j → ℝ => X.marked {s with V := rotateSpins R z s.V} act a) =
      fun _ => (1 : ℝ) := funext fun z => marked_empty X _ act a hm
  refine ⟨fun j R => ?_, fun j hj R hR => ?_⟩
  · rw [he]
    exact contDiffAt_const
  · rw [he]
    by_cases h : j = 0
    · subst j
      simp
    · rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Fin j → ℝ) h]
      simp

end SigmaModel.MarkedJets
