module

public import YMFlow.Lib.Resolvent.RJ2
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Ward.RAG1
public import YMFlow.M3.Proofs.Graphs.Decay
public import YMFlow.Lib.Ward.XQ1

/-!
# x.graphs, stage 4k: the decay of the pair in transport frames

In the units of the coarse lattice (`IsFine`) the pair commutes with all the magnetic translations (`mag_fine`, `col_fine`), and the
transport frames are the same (`frame_fineX`). The coefficients in transport frames are invariant under the translations, so the bounds
`ExD` at the rows of one cell give the uniform bound (`expDecay_of_exd`, `pair_decay`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open YMFlow.Lib.Resolvent (IsFine isFine_link isFine_pt)
open scoped Classical

variable {N : ℕ} {S S' : Type} {b : ℕ} {dS dSf : SiteData S} {dS' dS'f : SiteData S'} {X : Lie N} {F : TKer N S S'}

theorem magPhase_fine (hb : 0 < b) (X : Lie N) (t : ℝ) (u : Pt ℤ) (p : Dir → ℝ) (σ : ℝ) :
    magPhase (fineX b X) t (σ * (((coarseZ b u) 0 : ℝ) * p 1)) = magPhase X t (σ * ((u 0 : ℝ) * ((b : ℝ)⁻¹ • p) 1)) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold magPhase fineX
  rw [YMFlow.Lib.SUChart.adMat_smul, smul_smul]
  congr 2
  simp only [coarseZ, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The translations by `bℤ⁴` are all the translations in the units of the coarse lattice. -/
theorem mag_fine (hb : 0 < b) (hf : IsFine b dS dSf) (hf' : IsFine b dS' dS'f)
    (h : F.CommMagneticBy (fineX b X) (InCoarseZ b) dS dS') : F.CommMagnetic X dSf dS'f := fun u _ n s s' α β => by
  refine Eq.trans ?_ (h (coarseZ b u) (fun i => ⟨u i, rfl⟩) n s s' α β)
  refine congrArg _ (funext fun t => ?_)
  have e1 := magPhase_fine hb X t u (dS.pos s) 1
  have e2 := magPhase_fine hb X t u (dS'.pos s') (-1)
  rw [one_mul, one_mul] at e1
  rw [neg_one_mul, neg_one_mul] at e2
  rw [e1, e2, hf.pos, hf'.pos, hf.shift, hf'.shift]

theorem col_fine (hb : 0 < b) (h : F.CommColourX (fineX b X)) : F.CommColourX X := fun n s s' => by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 := h n s s'
  unfold fineX at h1
  rw [YMFlow.Lib.SUChart.adMat_smul, Matrix.smul_mul, Matrix.mul_smul] at h1
  exact smul_right_injective _ (by positivity) h1

/-- The transport frames in the two units agree. -/
theorem frame_fineX (hf : IsFine b dS dSf) (hf' : IsFine b dS' dS'f) (t : ℝ) (s : S) (s' : S') :
    F.frame X dSf dS'f t s s' = F.frame (fineX b X) dS dS' t s s' := by
  unfold TKer.frame
  rw [hf.pos, hf'.pos, YMFlow.Lib.Resolvent.Upsilon_smul, YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq]
  unfold fineX YMFlow.Lib.SUChart.ex
  rw [YMFlow.Lib.SUChart.adMat_smul, smul_smul]
  congr 3
  ring

/-- **The decay in transport frames from the decay at the rows of one cell.** -/
theorem expDecay_of_exd (hS : SOk dS) (hS' : SOk dS') (hE : FinCell dS) (hM : F.CommMagnetic X dS dS') (hC : F.CommColourX X)
    (hD : ExD (fun p : S × LieIdx N => dS.pos p.1) (fun q : S' × LieIdx N => dS'.pos q.1) (tl F.lab)) :
    F.ExpDecay X dS dS' := by
  obtain ⟨E, hE⟩ := hE
  obtain ⟨κ, hκ, C, hC0, k, h⟩ := hD
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hκ) 4
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  set a : ℝ := 3 * YMFlow.Lib.Taylor.cA (adMat X) with ha
  set W : ℝ := ∑ e ∈ E, (1 + enorm4 (dS.pos e)) ^ (k + 2) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun e _ => by have := Lib.Misc.enorm4_nonneg (dS.pos e); positivity
  set M : ℝ := (Fintype.card (LieIdx N) : ℝ) * (a * A * C * W) with hM'
  have key : ∀ (j : Fin 3) (e : S) (_ : e ∈ E) (s' : S') (α β : LieIdx N),
      |taylorCoeff j (fun t => F.frame X dS dS' t e s' α β)| ≤ M * Real.exp (-(κ / 2 * enorm4 (dS.pos e - dS'.pos s'))) :=
    fun j e he s' α β => by
      set d := enorm4 (dS.pos e - dS'.pos s') with hd
      have hd0 : 0 ≤ d := Lib.Misc.enorm4_nonneg _
      have hp := Lib.Misc.enorm4_nonneg (dS.pos e)
      have hk : 1 + |YMFlow.Lib.Misc.kU (dS'.pos s') (dS.pos e)| ≤ (1 + enorm4 (dS.pos e)) * (1 + d) ^ 2 := by
        have e1 : |YMFlow.Lib.Misc.kU (dS'.pos s') (dS.pos e)| = |YMFlow.Lib.Misc.kU (dS.pos e) (dS'.pos s')| := by
          rw [← abs_neg]; congr 1; unfold YMFlow.Lib.Misc.kU; ring
        rw [e1]; exact kU_le _ _
      have hU : ∀ γ, n3 (tT fun t => Upsilon X t (dS'.pos s') (dS.pos e) α γ) ≤
          a * (1 + enorm4 (dS.pos e)) ^ 2 * (A * Real.exp (κ / 2 * d)) := fun γ => by
        have e1 : (fun t => Upsilon X t (dS'.pos s') (dS.pos e) α γ) =
            fun t => YMFlow.Lib.SUChart.ex (adMat X) (YMFlow.Lib.Misc.kU (dS'.pos s') (dS.pos e) * t) α γ :=
          funext fun t => by rw [YMFlow.Lib.SUChart.Upsilon_eq]
        rw [e1]
        refine (n3_tT_ex _ _ _ _).trans ?_
        have h2 := pow_le_pow_left₀ (by positivity) hk 2
        calc 3 * (1 + |YMFlow.Lib.Misc.kU (dS'.pos s') (dS.pos e)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)
            ≤ 3 * ((1 + enorm4 (dS.pos e)) * (1 + d) ^ 2) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := by gcongr
          _ = a * (1 + enorm4 (dS.pos e)) ^ 2 * (1 + d) ^ 4 := by rw [ha]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hA d hd0) (by positivity)
      have e2 : (tT fun t => F.frame X dS dS' t e s' α β) = ∑ γ, (tT fun t => Upsilon X t (dS'.pos s') (dS.pos e) α γ) *
          tl F.lab (e, γ) (s', β) := by
        have e3 : (fun t => F.frame X dS dS' t e s' α β) =
            fun t => ∑ γ, Upsilon X t (dS'.pos s') (dS.pos e) α γ * F.eval t e s' γ β := funext fun t => by
          unfold TKer.frame; rw [Matrix.mul_apply]
        rw [e3, tT_sum _ _ fun γ => (contDiff_Ups X _ _ _ _).contDiffAt.mul (contDiff_eval F e s' γ β).contDiffAt]
        exact Finset.sum_congr rfl fun γ _ => (tT_mul (contDiff_Ups X _ _ _ _).contDiffAt
          (contDiff_eval F e s' γ β).contDiffAt).trans (congrArg _ (tT_eval F e s' γ β))
      have hw : (1 + enorm4 (dS.pos e)) ^ (k + 2) ≤ W :=
        Finset.single_le_sum (f := fun e => (1 + enorm4 (dS.pos e)) ^ (k + 2)) (fun e _ => by have := Lib.Misc.enorm4_nonneg (dS.pos e); positivity) he
      have h3 : |taylorCoeff j (fun t => F.frame X dS dS' t e s' α β)| ≤ n3 (tT fun t => F.frame X dS dS' t e s' α β) := by
        rw [← tT_apply (fun t => F.frame X dS dS' t e s' α β) j]
        exact abs_le_n3 _ _
      have hF : ∀ γ, n3 (tl F.lab (e, γ) (s', β)) ≤ C * (1 + enorm4 (dS.pos e)) ^ k * Real.exp (-(κ * d)) := fun γ => h (e, γ) (s', β)
      refine h3.trans ?_
      rw [e2]
      have hB : ∀ γ : LieIdx N, n3 ((tT fun t => Upsilon X t (dS'.pos s') (dS.pos e) α γ) * tl F.lab (e, γ) (s', β)) ≤
          a * (1 + enorm4 (dS.pos e)) ^ 2 * (A * Real.exp (κ / 2 * d)) * (C * (1 + enorm4 (dS.pos e)) ^ k * Real.exp (-(κ * d))) :=
        fun γ => (n3_mul_le _ _).trans (mul_le_mul (hU γ) (hF γ) (n3_nonneg _) (by positivity))
      refine (n3_sum_le _ _).trans ((Finset.sum_le_sum fun γ _ => hB γ).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM', mul_assoc (Fintype.card (LieIdx N) : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) _)
      have e4 : Real.exp (κ / 2 * d) * Real.exp (-(κ * d)) = Real.exp (-(κ / 2 * d)) := by rw [← Real.exp_add]; congr 1; ring
      calc a * (1 + enorm4 (dS.pos e)) ^ 2 * (A * Real.exp (κ / 2 * d)) * (C * (1 + enorm4 (dS.pos e)) ^ k * Real.exp (-(κ * d)))
          = a * A * C * (1 + enorm4 (dS.pos e)) ^ (k + 2) * (Real.exp (κ / 2 * d) * Real.exp (-(κ * d))) := by rw [pow_add]; ring
        _ = a * A * C * (1 + enorm4 (dS.pos e)) ^ (k + 2) * Real.exp (-(κ / 2 * d)) := by rw [e4]
        _ ≤ a * A * C * W * Real.exp (-(κ / 2 * d)) := by gcongr
  refine ⟨M, κ / 2, half_pos hκ, fun j s s' α β => ?_⟩
  obtain ⟨u, e, he, rfl⟩ := hE s
  obtain ⟨s'', rfl⟩ := (hS'.bij u).2 s'
  have h1 := congrFun (congrFun (YMFlow.Lib.Torus.tcM_frame_shift hS.pos hS'.pos hM hC u e s'' (j := j) (by omega)) α) β
  change taylorCoeff j _ = taylorCoeff j _ at h1
  rw [h1, hS.pos, hS'.pos, add_sub_add_right_eq_sub]
  exact key j e he s'' α β

/-! ## The fine sites -/

theorem sok_fineLink (hb : 0 < b) : SOk (fineLinkSites b) where
  neg u s := Sum.inl_injective ((sok_jointLink hb).neg u (.inl s))
  pos u s := (sok_jointLink hb).pos u (.inl s)

/-- The class `ExD` in the units of the coarse lattice. -/
theorem ExD.fine {α β : Type} {p : α → Dir → ℝ} {q : β → Dir → ℝ} {A : α → β → T3} (hb : 0 < b) (h : ExD p q A) :
    ExD (fun a => (b : ℝ)⁻¹ • p a) (fun c => (b : ℝ)⁻¹ • q c) A := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨κ, hκ, C, hC, k, h⟩ := h
  have hs : ∀ v : Dir → ℝ, enorm4 ((b : ℝ)⁻¹ • v) = (b : ℝ)⁻¹ * enorm4 v := fun v =>
    YMFlow.Lib.Misc.enorm4_smul (inv_pos.2 hb0).le v
  refine ⟨κ * b, by positivity, C * (b : ℝ) ^ k, by positivity, k, fun x y => (h x y).trans ?_⟩
  have hp := Lib.Misc.enorm4_nonneg (p x)
  have e1 : κ * b * enorm4 ((b : ℝ)⁻¹ • p x - (b : ℝ)⁻¹ • q y) = κ * enorm4 (p x - q y) := by
    rw [← smul_sub, hs]; field_simp
  have e2 : 1 + enorm4 (p x) ≤ b * (1 + enorm4 ((b : ℝ)⁻¹ • p x)) := by
    rw [hs, mul_add, mul_inv_cancel_left₀ hb0.ne']; linarith
  show _ ≤ C * (b : ℝ) ^ k * (1 + enorm4 ((b : ℝ)⁻¹ • p x)) ^ k * Real.exp (-(κ * b * enorm4 ((b : ℝ)⁻¹ • p x - (b : ℝ)⁻¹ • q y)))
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc C * (1 + enorm4 (p x)) ^ k ≤ C * ((b : ℝ) * (1 + enorm4 ((b : ℝ)⁻¹ • p x))) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e2 k) hC
    _ = _ := by rw [mul_pow, mul_assoc]

/-! ## The pair -/

section Pair

variable {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}
  {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} [Nontrivial (CV N)]

/-- **The pair decays exponentially in transport frames**, in the units of the coarse lattice. -/
theorem pair_decay_coarse (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0) :
    (tk (mG h).m).ExpDecay X (fineLinkSites K.b) (fineLinkSites K.b) ∧
      (tk (mN K X).m).ExpDecay X (finePtSites K.b) (fineLinkSites K.b) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨-, g1, g2, -, -, n1, n2, -⟩ := pair_on h hKD
  have dG : ExD (fun p : Link ℤ × LieIdx N => linkSites.pos p.1) (fun p : Link ℤ × LieIdx N => linkSites.pos p.1)
      (tl (tk (mG h).m).lab) := exd_mG h
  have dN : ExD (fun p : Pt ℤ × LieIdx N => ptSites.pos p.1) (fun p : Link ℤ × LieIdx N => linkSites.pos p.1)
      (tl (tk (mN K X).m).lab) := exd_mN K X
  exact ⟨expDecay_of_exd (sok_fineLink hb) (sok_fineLink hb) (finCell_fineLink hb) (mag_fine hb (isFine_link _) (isFine_link _) g1)
      (col_fine hb g2) (dG.fine hb),
    expDecay_of_exd (sok_finePts hb) (sok_fineLink hb) (YMFlow.Lib.Ward.finCell_finePt hb) (mag_fine hb (isFine_pt _) (isFine_link _) n1)
      (col_fine hb n2) (dN.fine hb)⟩

/-- **The pair decays exponentially in transport frames.** -/
theorem pair_decay (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0) :
    (tk (mG h).m).ExpDecay (fineX K.b X) linkSites linkSites ∧ (tk (mN K X).m).ExpDecay (fineX K.b X) ptSites linkSites := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hb0 : (0 : ℝ) < K.b := by exact_mod_cast hb
  have hs : ∀ v w : Dir → ℝ, enorm4 ((K.b : ℝ)⁻¹ • v - (K.b : ℝ)⁻¹ • w) = (K.b : ℝ)⁻¹ * enorm4 (v - w) := fun v w => by
    rw [← smul_sub]; exact YMFlow.Lib.Misc.enorm4_smul (inv_pos.2 hb0).le _
  obtain ⟨⟨C, κ, hκ, h1⟩, C', κ', hκ', h2⟩ := pair_decay_coarse h hKD
  refine ⟨⟨C, κ * (K.b : ℝ)⁻¹, by positivity, fun j s s' α β => ?_⟩, C', κ' * (K.b : ℝ)⁻¹, by positivity, fun j s s' α β => ?_⟩
  · have := h1 j s s' α β
    simp only [frame_fineX (isFine_link _) (isFine_link _)] at this
    rwa [(isFine_link _).pos, (isFine_link _).pos, hs, ← mul_assoc] at this
  · have := h2 j s s' α β
    simp only [frame_fineX (isFine_pt _) (isFine_link _)] at this
    rwa [(isFine_pt _).pos, (isFine_link _).pos, hs, ← mul_assoc] at this

end Pair

end YMFlow.M3.Proofs.Graphs
