module

public import SigmaModel.Proofs.Exp.KineticExponent.Balance
public import SigmaModel.Proofs.Exp.KineticExponent.Branches
public import SigmaModel.Proofs.Exp.KineticExponent.Tails
public import SigmaModel.Proofs.Exp.KineticExponent.Polynomial
public import SigmaModel.Proofs.Exp.KineticExponent.Choice
public import SigmaModel.Statements.Exp.Scales
import SigmaModel.Proofs.Loc.Near.FrozenMasks

/-!
# KineticExponentIdentity (L1433–L1467, L1494–L1499)

Split the energy into the truncated identity and both tails, subtract the selected affine squares,
and restore the stationary squares. The old polynomials use the absolute coefficient regrouping.
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable [Fintype G] [Fintype G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')

omit [Fintype G] in
private theorem no_output {act : Finset (EdgeOf G)} {A : G' → Option Lattice}
    (hact : X.IsActive s act A) (hR : 0 < X.S.rStar) (hu : 0 < X.u')
    (hm : ¬ hasOutput s.m) (e : EdgeOf G') :
    ‖X.T'.diff s.V e‖ ≤ X.u' ∧ X.T'.mask X.S.rStar X.u' s.V e = 1 := by
  have hs (e : EdgeOf G') : ‖X.T'.diff s.V e‖ ≤ X.u' := by
    apply le_of_not_gt
    intro h
    exact hm ⟨e, (hact.outs e (by simp [Periods.bondsIn])).2 h⟩
  refine ⟨hs e, mask_from_short X.T' s.V e hR hu ?_⟩
  intro f _
  rw [LocNear.plane_chord]
  exact hs _

private theorem old_poly {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (hC : CoefBound X.poly σ C) (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hm : ∀ E, X.graphMask s E = if X.T.Short X.u E s.q then 1 else 0) :
    (∑ o : G', ∑ P : Finset G', X.polyExp s 1 o P) +
      (∑ o : G', ∑ P : Finset G', X.polyExp s 2 o P) =
      -X.T.polySum X.sym X.poly X.b X.u s.q := by
  rw [poly_regroup X s hC hg hc hm, poly_regroup X s hC hg hc hm]
  unfold Periods.polySum polyValue
  rw [← neg_add, sum_filter, sum_filter, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  have h : p.1 = 1 ∨ p.1 = 2 := by
    simp [polyOrders] at hp
    rcases hp with h | h | h | h | h <;> simp [h]
  rcases h with h | h <;> simp [h]

private theorem pointwise {Cl : StepClass} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (hCl : Cl.IsValid) (ε : ℕ → EdgeCoef) (κ : Lattice → ℝ) (C₀ : Lattice → Lattice → ℝ)
    (hS : X.S = StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R ε)
    (hk : X.O.IsRegularStep X.g Cl.A Cl.F Cl.c₀ Cl.c Cl.B κ C₀
      (ε X.lvl) (ε (X.lvl + 1))) (hC : CoefBound X.poly σ C)
    (hc : X.T.IsCoarse X.g X.T') (hu : 0 < X.u) (hu' : 0 < X.u')
    (hM : X.S.rStar * Real.log (2 / X.u) ≤ X.M)
    (hM' : (X.g.side : ℝ) * (X.S.rStar * Real.log (2 / X.u')) ≤ X.M)
    (hside : (X.g.side : ℝ) + 1 ≤ X.M) (hsmall : Cl.A 0 * X.g.side * X.u ≤ 1 / 4)
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) (hact : X.IsActive s act A) :
    ((-X.b * X.T.energy X.S X.lvl X.u s.q - X.T.polySum X.sym X.poly X.b X.u s.q -
        X.b / 2 * ∑ Y, ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ^ 2 : ℝ) : 𝕜) =
      ((-X.b * X.T'.energy X.S (X.lvl + 1) X.u' s.V - X.b * X.assigned s A -
        X.b / 2 * ∑ h ∈ X.rows s.B s.m,
          (‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2 - ‖X.resid s h‖ ^ 2) +
        ∑ x ∈ X.free s.B s.m, X.beyond s.m 14 (X.T.sitePlace x)
          (Real.log (inner ℝ (X.parent s.V x : Amb n) (s.q x))) : ℝ) : 𝕜) +
      X.total s {.loc, .tail, .poly 0, .poly 1} := by
  have he : X.edges s.B = Finset.univ := by
    rw [hact.region, edges_univ X hk.grid.lawful hc]
  have he' : X.T'.bondsIn s.B = Finset.univ := by
    rw [hact.region]
    ext e
    simp [Periods.bondsIn]
  have hc₀ : 0 ≤ X.S.c₀ := by
    rw [hS]
    change 0 ≤ Cl.c₀
    linarith [hCl.d_pos, hCl.d_lt]
  have hR : 0 < X.S.rStar := by
    rw [hS]
    change 0 < Cl.R
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hCl.c_pos.le h
    linarith [hCl.radius, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  have hA (Y : s.B) (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift Y))) : A Y = none :=
    far_choice X s hk.grid hside hu hsmall he hact.tests Y Y.property hf
  obtain ⟨hF,hB,hbond,hplaq⟩ :=
    branch_equalities X s A hc₀ hu hu' hR hk.grid.lawful hc hM hM' he hact hA
  have hbal := balance X s A hc₀ hu'.le hF hB hbond hplaq
  obtain ⟨hroot,hroot'⟩ := root_abs hk.bounded hCl.c_pos.le
  have hin := tail_input X s A ε hS hk.step.2.2.2.1 he hroot
  have hout := tail_output X s A ε hS hk.step.2.2.2.2 he' hroot'
    (no_output X s hact hR hu')
  have hpoly := old_poly X s hC hk.grid.lawful hc
    (graphMask_eq X s hu hact.tests he)
  have hloc := local_sum X s
  have hobs : (∑ Y : s.B, ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ^ 2) =
      ∑ Y : G', ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ^ 2 := by
    symm
    exact sum_subtype Finset.univ (fun Y => by simp [hact.region]) _
  rw [hobs] at hbal
  have htotal : X.total s {.loc, .tail, .poly 0, .poly 1} =
      ((∑ o, X.locExp s o) + X.b *
        ((∑ o : G', ∑ P : Finset G', X.tailOut s o P) -
          (∑ o : G', ∑ P : Finset G', X.tailIn s o P)) +
        (∑ o : G', ∑ P : Finset G', X.polyExp s 1 o P) +
        (∑ o : G', ∑ P : Finset G', X.polyExp s 2 o P) : ℝ) := by
    unfold StepOn.total
    rw [Finset.sum_insert (by decide :
      TermKind.loc ∉ ({.tail, .poly 0, .poly 1} : Finset TermKind)),
      Finset.sum_insert (by decide : TermKind.tail ∉ ({.poly 0, .poly 1} : Finset TermKind)),
      Finset.sum_insert (by decide : TermKind.poly 0 ∉ ({.poly 1} : Finset TermKind)),
      Finset.sum_singleton]
    simp only [StepOn.expo]
    simp only [Finset.sum_ite_eq', mem_univ, ite_true]
    change (∑ o, ((X.locExp s o : ℝ) : 𝕜)) +
      ((∑ o, ∑ P, ((X.b * (X.tailOut s o P - X.tailIn s o P) : ℝ) : 𝕜)) +
        ((∑ o, ∑ P, ((X.polyExp s 1 o P : ℝ) : 𝕜)) +
          (∑ o, ∑ P, ((X.polyExp s 2 o P : ℝ) : 𝕜)))) = _
    simp_rw [← RCLike.ofReal_sum]
    rw [← RCLike.ofReal_add, ← RCLike.ofReal_add, ← RCLike.ofReal_add]
    apply congrArg (fun x : ℝ => (x : 𝕜))
    simp only [mul_sub, sum_sub_distrib, ← mul_sum]
    ring
  rw [htotal, ← RCLike.ofReal_add]
  apply congrArg (fun x : ℝ => (x : 𝕜))
  rw [hloc, hin, hout]
  simp only [affineSq, StepOn.rowStat, sum_sub_distrib, ← sum_div] at hbal ⊢
  linear_combination -X.b * hbal - hpoly

private theorem scale_bounds (X₀ : StepData) (K R a S : ℝ) (h : X₀.IsLarge 1 K)
    (hK : 1 ≤ K) (hR : 0 < R) (ha : 0 ≤ a) (hS : 1 ≤ S)
    (hside : (X₀.g.side : ℝ) ≤ S) (hKR : S * R ≤ K)
    (hKS : S + 1 ≤ K) (hKa : 8 * a * S ≤ K) :
    R * Real.log (2 / X₀.u) ≤ X₀.M ∧
      X₀.g.side * (R * Real.log (2 / X₀.u')) ≤ X₀.M ∧
      (X₀.g.side : ℝ) + 1 ≤ X₀.M ∧
      a * X₀.g.side * X₀.u ≤ 1 / 4 := by
  have hR' : R ≤ K := (le_mul_of_one_le_left hR.le hS).trans hKR
  have hu := h.ratioU.1
  have hu' : 0 < X₀.u' := hu.trans_le h.ratioU.2.1
  have hl : Real.log (2 / X₀.u') ≤ Real.log (2 / X₀.u) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hu h.ratioU.2.1)
  have hM₀ : 0 ≤ (X₀.M : ℝ) := Nat.cast_nonneg _
  have hM₁ := h.mask
  have hlog (r : ℝ) (hr : 0 ≤ r) (hrK : r ≤ K) : r * Real.log (2 / X₀.u) ≤ X₀.M := by
    by_cases hs : 0 ≤ Real.log (2 / X₀.u)
    · exact (mul_le_mul_of_nonneg_right hrK hs).trans hM₁
    · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_ge hs)).trans hM₀
  refine ⟨hlog R hR.le hR', ?_, by linarith [h.range.1], ?_⟩
  · have hSR : (X₀.g.side : ℝ) * R ≤ K :=
      (mul_le_mul_of_nonneg_right hside hR.le).trans hKR
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (hlog _ (by positivity) hSR)
  · have he : 0 ≤ X₀.eps := by unfold StepData.eps; positivity
    have hbig : X₀.p ≤ X₀.big := by unfold StepData.big; linarith
    have hs := h.small
    rw [pow_one] at hs
    have hKu : K * X₀.u ≤ 2 := by
      calc
        _ ≤ K * (2 * (X₀.eps * X₀.p)) := mul_le_mul_of_nonneg_left h.window.2 (by linarith)
        _ ≤ 2 * (K * X₀.big * X₀.eps) := by
          have := mul_le_mul_of_nonneg_left hbig (show 0 ≤ K * X₀.eps by positivity)
          linarith only [this]
        _ ≤ 2 := by linarith
    have hA := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hside (show 0 ≤ 8 * a by positivity)).trans hKa) hu.le
    linarith only [hA, hKu]

end SigmaModel.KineticExponentIdentity

namespace SigmaModel

open KineticExponentIdentity in
theorem KineticExponentIdentity.proof_of (hLarge : LargeStep.Stmt) :
    KineticExponentIdentity.Stmt := by
  intro n Cl hn hCl
  obtain ⟨P₀,hP₀⟩ := hLarge n 1 Cl hn
  refine ⟨0, 2, P₀, ?_⟩
  intro L hL σ a
  refine ⟨1, le_rfl, ?_⟩
  intro W hW
  refine ⟨1, le_rfl, ?_⟩
  intro Kc hKc
  refine ⟨1, le_rfl, ?_⟩
  intro P hP
  let S : ℝ := 5 * L
  let a₀ := max (Cl.A 0) 0
  let K := max 1 (max (S * Cl.R) (max (S + 1) (8 * a₀ * S)))
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨H₀,hH₀⟩ := hP₀ P hP L hL K hK
  refine ⟨H₀, ?_⟩
  intro H hH k hk X₀ hX₀
  have hl := hH₀ H hH σ a W Kc k hk X₀ hX₀
  intro 𝕜 _ G G' _ _ X r δ κ hX hReg
  subst X₀
  intro _ _ s act A hact
  obtain ⟨ε, κ₀, C₀, hS, hker, _⟩ := hX₀.kernels
  have hR : 0 < Cl.R := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hCl.c_pos.le h
    linarith [hCl.radius, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  have hside : (X.g.side : ℝ) ≤ S := by
    rcases hX₀.side with h | h <;> rw [h] <;> push_cast <;> dsimp [S] <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
  obtain ⟨hm,hm',hs,hsmall⟩ := scale_bounds X.toStepData K Cl.R a₀ S hl hK hR
    (le_max_right _ _) (by dsimp [S]; exact_mod_cast (show 1 ≤ 5 * L by omega))
    hside (by simp [K]) (by simp [K]) (by simp [K])
  have hsmall' : Cl.A 0 * X.g.side * X.u ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Nat.cast_nonneg _)) hl.ratioU.1.le).trans hsmall
  apply pointwise X s hCl ε κ₀ C₀ hS hker hX₀.coef hReg.coarse hl.ratioU.1
    (hl.ratioU.1.trans_le hl.ratioU.2.1) _ _ hs hsmall' act A hact
  · simpa [hS, StepGeometry.ofRoots] using hm
  · simpa [hS, StepGeometry.ofRoots] using hm'

end SigmaModel
