module

public import SigmaModel.Statements.Stiff.GaussianParts
import SigmaModel.Proofs.Stiff.RegularMapDecay.Chart
import SigmaModel.Proofs.Stiff.RegularMapDecay.Covariance
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Compact.Quartic.Quadratic
import SigmaModel.Proofs.Stiff.InitialGrid.ChartJets
import SigmaModel.Proofs.Stiff.InitialGrid.Remainder
import SigmaModel.Proofs.Stiff.JetStep.PoleJet
import SigmaModel.Proofs.Stiff.RegularSize.SchurSubtraction

/-!
# RegularMapDecay

P2:L2735–2736: the coefficients of the finite map on an actual grid decay. The outer Schur
matrix decays since the prediction does. The two Gaussian corrections are sums of local
monomials: the pole jets of the incoming energy (decay at the fine rate `csp ≥ 8 / L`), the block
observation terms and the area terms. A derivative in an outer label uses one prediction, and a
covariance of two monomials keeps only pairings which join them, so it decays between their
centres. The rate depends on `c`, `B`, `a` only; the constant also on `L`, `csp` and `M`.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred SigmaModel.DriftMapFold
open scoped Matrix

namespace RegularMapDecay

/-- The pole jets of an incoming energy decay in the fine diameter. -/
private theorem pole_bound (d m : ℕ) (hm : 1 ≤ m) (hm6 : m ≤ 6) {csp B : ℝ} (hcsp : 0 < csp)
    (hB : 0 ≤ B) (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : ℕ) [NeZero R] (τ b M' p : ℝ)
      (U : Config (Site R R) (d + 1) → ℝ) (Q : Matrix (Site R R) (Site R R) ℝ), 0 < τ →
      StepRegular τ csp b M M' p U Q →
      (∀ x y, |Q x y| ≤ B * Real.exp (-2 * csp * siteDist x y)) →
      ∀ (I : Fin m → Site R R) (w : Fin m → Amb d), (∀ j, ‖w j‖ ≤ 1) →
        |poleJet (m := m) U I w| ≤ K * Real.exp (-csp * diameter I) := by
  obtain ⟨q, hq, hquad⟩ := CompactInitialGrid.quadratic_jets (d + 1) hcsp
  obtain ⟨Γ, hΓ, hpole⟩ := CompactInitialGrid.poleJet_bound d m hm
  set β : ℝ := M 4 + M 5 + M 6 with hβ
  have hβ0 : 0 ≤ β := by
    have h₄ := hM 4
    have h₅ := hM 5
    have h₆ := hM 6
    positivity
  have hqB : 0 ≤ q * B := mul_nonneg hq.le hB
  refine ⟨Γ * β + Γ * (q * B), add_nonneg (mul_nonneg hΓ.le hβ0) (mul_nonneg hΓ.le hqB), ?_⟩
  intro R _ τ b M' p U Q hτ hstep hQ I w hw
  have hU := hstep.1
  have hG := CompactQuartic.quadratic_smooth (n := d + 1) (τ := τ) Q
  have he : normalizedExtension (remainder Q U) =
      normalizedExtension U - normalizedExtension (spinQuadratic Q) := by
    funext v
    by_cases h : ∀ x, v x ≠ 0
    · simp only [normalizedExtension, Pi.sub_apply, dite_eq_left h, remainder]
    · simp only [normalizedExtension, Pi.sub_apply, dite_eq_right h, sub_zero]
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (remainder Q U))
      (ambientChart (chart τ)) := by
    rw [he]
    exact hU.sub hG
  have hsplit : U = fun x => remainder Q U x + 1 * spinQuadratic Q x := by
    funext x
    simp only [remainder, one_mul, sub_add_cancel]
  have h₁ := hpole R τ (remainder Q U) hτ hF β csp hβ0 (fun x hx k hk hkm J v hv => by
    refine ((hstep.2.2.2 k hk (by omega) J v hv x hx).1).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h₄ := hM 4
    have h₅ := hM 5
    have h₆ := hM 6
    have hk6 : k ≤ 6 := hkm.trans hm6
    have h : max 4 k = 4 ∨ max 4 k = 5 ∨ max 4 k = 6 := by omega
    rcases h with h | h | h <;> rw [h, hβ] <;> linarith) I w hw
  have h₂ := hpole R τ (spinQuadratic Q) hτ hG (q * B) csp hqB (fun x _ k hk hkm J v hv =>
    (hquad R Q B hB (fun x y => by
      rw [← neg_mul]
      exact hQ x y) k hk (by omega) J v hv x).1) I w hw
  have hadd := CompactInitialGrid.poleJet_add_mul hτ hF hG 1 I w
  rw [← hsplit, one_mul] at hadd
  rw [hadd]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

private theorem diameter_attained {R m : ℕ} [NeZero m] (I : Fin m → Site R R) :
    ∃ j k, diameter I = siteDist (I j) (I k) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m × Fin m))
    (fun p => siteDist (I p.1) (I p.2)) Finset.univ_nonempty
  refine ⟨p.1, p.2, le_antisymm ?_ (CompactQuartic.dist_le_diameter I p.1 p.2)⟩
  exact CompactQuartic.diameter_le I fun j k => hp (j, k) (Finset.mem_univ _)

private theorem proof_aux : RegularMapDecay.Stmt := by
  intro d hd φ hφ c B a hc hB ha
  set θ := covarianceRate c B a with hθ
  have hθ0 : 0 < θ := covarianceRate_pos hc hB.le ha
  set s := min (min a θ) 1 / 1000 with hs
  have hs0 : 0 < s := div_pos (lt_min (lt_min ha hθ0) one_pos) (by norm_num)
  have hsa : s ≤ a := by
    have h := (min_le_left (min a θ) 1).trans (min_le_left a θ)
    rw [hs]
    linarith
  have hsθ : 12 * s ≤ θ := by
    have h := (min_le_left (min a θ) 1).trans (min_le_right a θ)
    rw [hs]
    linarith
  have hs1 : s ≤ 1 / 1000 := by
    rw [hs]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨s / 2, half_pos hs0, fun csp hcsp => ⟨10, le_rfl, fun L hL hscale M hM => ?_⟩⟩
  set KP := max 1 B with hKP
  set KC := max 1 (2 * (L : ℝ) ^ 2 / c * Real.exp (8 * θ)) with hKC
  have hKP1 : 1 ≤ KP := le_max_left _ _
  have hKC1 : 1 ≤ KC := le_max_left _ _
  obtain ⟨T4, hT4, hpole4⟩ := pole_bound d 4 (by norm_num) (by norm_num) hcsp hB.le M hM
  obtain ⟨T6, hT6, hpole6⟩ := pole_bound d 6 (by norm_num) (by norm_num) hcsp hB.le M hM
  obtain ⟨N4, hN4, ht4⟩ := tensor_family d L 3 (by norm_num) (b := 1 / 24) hcsp hT4 hscale
  obtain ⟨N6, hN6, ht6⟩ := tensor_family d L 5 (by norm_num) (b := 1 / 720) hcsp hT6 hscale
  obtain ⟨C4, hC4, hc4⟩ := chart_family d L 4 (by norm_num) hL φ hφ
  obtain ⟨C6, hC6, hc6⟩ := chart_family d L 6 (by norm_num) hL φ hφ
  obtain ⟨Na, hNa, harea⟩ := area_families d L
  obtain ⟨Ms, hMs, hmass⟩ := CompactQuartic.exp_mass (a := s / 2) (half_pos hs0)
  set N := (N4 + C4 + Na) + (N6 + C6 + Na) with hN
  have hN0 : 0 ≤ N := by positivity
  set Cm := 2 * (meanBudget KC KP * (N * Ms)) + covBudget KC KP * (N * Ms) ^ 2 with hCm
  have hCm0 : 0 ≤ Cm := by
    have h₁ := (meanBudget_pos (zero_lt_one.trans_le hKC1) (zero_lt_one.trans_le hKP1)).le
    have h₂ := (covBudget_pos (zero_lt_one.trans_le hKC1) (zero_lt_one.trans_le hKP1)).le
    exact add_nonneg (mul_nonneg two_pos.le (mul_nonneg h₁ (mul_nonneg hN0 hMs.le)))
      (mul_nonneg h₂ (sq_nonneg _))
  clear_value Cm
  refine ⟨(1 + B) + Cm, by linarith, ?_⟩
  intro g hgL D hDφ M' p Cc ac Ch ch vh Ader j hInput
  obtain ⟨hg, _, htests, hprec, hquadratic, hstep, _⟩ := hInput
  unfold ConditionalData.Precision at hprec
  rw [hDφ] at hprec
  obtain ⟨hsym, hco, hrow, _, _, hpred⟩ := hprec
  have hτ : 0 < D.tests.τ := htests.2.2.2.2.1
  refine ⟨fun Y Z => ?_, fun m hm I v hv => ?_⟩
  · refine (RegularSizeEstimate.schur_entry_bound hφ hB.le hpred Y Z).trans
      (mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (by linarith)) (Nat.cast_nonneg _)
  have hm2 : 2 ≤ m := by omega
  have hm6 : m ≤ 6 := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨j₀, k₀, hdiam⟩ := diameter_attained I
  set Cov : Matrix g.X g.X ℝ :=
    (Matrix.of D.tensors.K + (g.Q φ)ᵀ * g.Q φ)⁻¹ with hCov
  have hL2 : (0 : ℝ) < g.L := by
    have h := hg.2.1
    exact_mod_cast (show 0 < g.L by omega)
  have hCovPSD : Cov.PosSemidef :=
    (posDef_of_coercive (g.A φ D.incoming.K) (div_pos hc (pow_pos hL2 2)) hsym hco).inv.posSemidef
  have hCovBound (x y : g.X) : |Cov x y| ≤
      KC * Real.exp (-(12 * s) * siteDist (g.index x) (g.index y)) := by
    have h : |Cov x y| ≤ 2 * (g.L : ℝ) ^ 2 / c *
        Real.exp (-θ * (siteDist x y / g.L)) :=
      inverse_decay (g.A φ D.incoming.K) hc hB.le ha hL2 hsym hco hrow x y
    have hcoarse := coarse_dist_le g hg x y
    have hexp : Real.exp (-θ * (siteDist x y / g.L)) ≤
        Real.exp (8 * θ) * Real.exp (-(12 * s) * siteDist (g.index x) (g.index y)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h₁ := mul_le_mul_of_nonneg_left hcoarse hθ0.le
      have h₂ := mul_le_mul_of_nonneg_right hsθ
        (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) (g.index y)))
      linarith
    refine h.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_)
    rw [← mul_assoc, hgL]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  let F : Field d g.X g.Y :=
    { δ := fun y z => siteDist y z
      cell := g.index
      P := fun x y => (Cov * (g.Q φ)ᵀ) x y
      S := Matrix.of fun x y : g.X × Fin d => if x.2 = y.2 then Cov x.1 y.1 else 0
      s := s
      KP := KP
      KC := KC
      δ_nonneg := fun _ _ => Nat.cast_nonneg _
      δ_self := fun x => by rw [(Bg.PathGeometry.dist_zero_iff x x).mpr rfl, Nat.cast_zero]
      δ_comm := fun x y => by rw [Bg.PathGeometry.dist_comm]
      δ_triangle := fun x y z => by exact_mod_cast Bg.PathGeometry.dist_triangle x y z
      s_nonneg := hs0.le
      one_le_KP := hKP1
      one_le_KC := hKC1
      posSemidef := by
        have he : (Matrix.of fun x y : g.X × Fin d => if x.2 = y.2 then Cov x.1 y.1 else 0) =
            Matrix.kroneckerMap (fun a b => a * b) Cov (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext x y
          simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
            mul_one, mul_zero]
        rw [he]
        exact hCovPSD.kronecker Matrix.PosSemidef.one
      P_bound := fun x Y => by
        have h := hpred x Y 0
        have h' : |g.P φ D.incoming.K x Y| ≤ B * Real.exp (-a * siteDist (g.index x) Y) :=
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans h
        refine h'.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (zero_le_one.trans hKP1))
        exact mul_le_mul_of_nonneg_right (neg_le_neg hsa) (Nat.cast_nonneg _)
      S_bound := fun x y => by
        rw [Matrix.of_apply]
        split_ifs
        · exact hCovBound x.1 y.1
        · rw [abs_zero]
          exact mul_nonneg (zero_le_one.trans hKC1) (Real.exp_pos _).le }
  have hmulti (k : ℕ) (J : Fin k → g.X) :
      ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin k => Amb d) ℝ,
        ∀ w, (poleJet D.incoming.U : DriftTensor d g.X k) J w = A w :=
    ReferenceJetStep.pole_multilinear D.incoming.U J
  have hbound := hquadratic.2.2.2
  obtain ⟨V4, hV4⟩ := ht4 g hg hgL F rfl (fun _ _ => rfl) hs1 D.tensors.F (hmulti 4)
    (hpole4 g.fine D.tests.τ D.b M' p D.incoming.U D.incoming.K hτ hstep hbound)
  obtain ⟨V6, hV6⟩ := ht6 g hg hgL F rfl (fun _ _ => rfl) hs1 D.tensors.G (hmulti 6)
    (hpole6 g.fine D.tests.τ D.b M' p D.incoming.U D.incoming.K hτ hstep hbound)
  obtain ⟨A4, _, W4, hW4⟩ := hc4 g hg hgL F rfl
  obtain ⟨A6, _, W6, hW6⟩ := hc6 g hg hgL F rfl
  obtain ⟨⟨E2, hE2⟩, ⟨E4, hE4⟩⟩ := harea g hg hgL F rfl
  have hle₁ : N4 + C4 + Na ≤ N := le_add_of_nonneg_right (by positivity)
  have hle₂ : N6 + C6 + Na ≤ N := le_add_of_nonneg_left (by positivity)
  let V := ((V4.add W4).add E2).mono hle₁
  let W := ((V6.add W6).add E4).mono hle₂
  have haction : ∀ u w, driftActionTerms (g.Q φ) D.tensors u w =
      (∑ i, (V.V i).eval u w, ∑ i, (W.V i).eval u w) := by
    intro u w
    have h₁ : ∑ i, (V.V i).eval u w =
        ((∑ i, (V4.V i).eval u w) + ∑ i, (W4.V i).eval u w) + ∑ i, (E2.V i).eval u w := by
      change ∑ i : (_ ⊕ _) ⊕ _, (Sum.elim (Sum.elim V4.V W4.V) E2.V i).eval u w = _
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have h₂ : ∑ i, (W.V i).eval u w =
        ((∑ i, (V6.V i).eval u w) + ∑ i, (W6.V i).eval u w) + ∑ i, (E4.V i).eval u w := by
      change ∑ i : (_ ⊕ _) ⊕ _, (Sum.elim (Sum.elim V6.V W6.V) E4.V i).eval u w = _
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [h₁, h₂, hV4, hW4, hE2, hV6, hW6, hE4]
    unfold driftActionTerms
    refine Prod.ext ?_ ?_ <;> ring
  have hfallback : g.X × Fin d := (0, ⟨0, by omega⟩)
  have h := F.corrections_bound (N := N) (M := Ms) hN0 (fun y => hmass g.coarse y) V W
    (g.Q φ) D.tensors haction rfl rfl hfallback hm6 I v hv j₀ k₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show Cm ≤ 1 + B + Cm by linarith)
    (Real.exp_pos _).le)
  rw [hdiam, hCm]
  exact h

end RegularMapDecay

theorem RegularMapDecay.proof : RegularMapDecay.Stmt := RegularMapDecay.proof_aux

end SigmaModel
