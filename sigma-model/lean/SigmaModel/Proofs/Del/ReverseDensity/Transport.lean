module

public import SigmaModel.Proofs.Del.ReverseDensity.Density
public import SigmaModel.Proofs.Del.ReverseDensity.Commute
public import SigmaModel.Proofs.Del.ReverseDensity.Increment
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# The density identity on the restriction, for u.del.reverseDensity (P2:L3790–3793)
On the support of the joint cutoff the affected residual factors are flat, the
histories commute with the rotation, and the ratio of the joint densities is the
exponential of the increment of the incoming and noise energies.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelReverseDensity

variable {g : Grid} [LinearOrder g.TestLabel]

/-- What the positivity of the joint cutoff says. -/
theorem cut_pos (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y) (S : Config g.X 3)
    (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v) (z : Config g.X 3 × p.Collection)
    (h : 0 < DelJointCut p F S χ v z) :
    (∀ a ∈ memberList z.2, Disjoint a.sites F) ∧
      ∀ x, g.index x ∈ F → dist (z.1 x) (S x) < v := by
  unfold DelJointCut at h
  by_cases hd : ∀ a ∈ memberList z.2, Disjoint a.sites F
  swap
  · rw [ite_eq_right hd] at h
    exact absurd h (lt_irrefl _)
  rw [ite_eq_left hd] at h
  refine ⟨hd, fun x hx => ?_⟩
  by_contra hlt
  have h0 : χ.f (dist (z.1 x) (S x) / v) = 0 := by
    refine χ.zero _ ?_
    rw [ge_iff_le, le_div_iff₀ hv, one_mul]
    exact le_of_not_gt hlt
  rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) h0] at h
  exact lt_irrefl _ h

/-- The cutoff is one when no history meets `F` and the spins over `F` are close. -/
theorem cut_eq_one (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y) (S : Config g.X 3)
    (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v) (z : Config g.X 3 × p.Collection)
    (h1 : ∀ a ∈ memberList z.2, Disjoint a.sites F)
    (h2 : ∀ x, g.index x ∈ F → dist (z.1 x) (S x) ≤ v / 2) :
    DelJointCut p F S χ v z = 1 := by
  unfold DelJointCut
  rw [ite_eq_left h1]
  refine Finset.prod_eq_one fun x hx => χ.one _ ?_
  rw [div_le_iff₀ hv]
  have := h2 x (Finset.mem_filter.1 hx).2
  linarith

theorem dist_spin (a b : Sph 3) : dist a b = ‖(a : Amb 3) - b‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

omit [LinearOrder g.TestLabel] in
theorem noiseChord_congr {φ : ℝ → ℝ} (q q' : Config g.X 3) (V V' : Config g.Y 3) (Y : g.Y)
    (hq : ∀ x, g.index x = Y → q x = q' x) (hV : V Y = V' Y) :
    g.noiseChord φ q V Y = g.noiseChord φ q' V' Y := by
  have hm : g.mean φ q Y = g.mean φ q' Y := by
    unfold Grid.mean
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : g.index x = Y
    · rw [hq x hx]
    · have h0 : g.Q φ Y x = 0 := by
        unfold Grid.Q Grid.raw
        rw [ite_eq_right hx, zero_div]
      rw [h0, zero_smul, zero_smul]
  unfold Grid.noiseChord
  rw [hm, hV]

/-- One pair of coarse fields with the rotation which matches their minima. -/
structure PairFacts (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (S : Config g.Y 3 → Config g.X 3) (V V' : Config g.Y 3) (P₀ F : Finset g.Y) (v : ℝ)
    (O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3) (C : ℝ) (Q : ℕ) (c₀ cPath θ : ℝ)
    (alloc : Allocation g) : Prop where
  valid : D.tests.Valid
  rules : RuleProperties p C Q c₀ cPath
  step : ObservationStep g p D.φ D.tests D.incoming.U D.centres θ alloc
  b : D.b = p.b
  Z : p.Z ∅ = D.Z
  Z_pos : ∀ r ∈ p.chart, 0 < p.Z ∅ r
  support : ∀ r ∈ p.output, ∀ γ, p.active ∅ r γ → Collection.undo γ r ∈ p.chart
  V_mem : V ∈ chart D.tests.τ
  V'_mem : V' ∈ chart D.tests.τ
  V_cut : Ecut D.tests.rate V < 8 * D.tests.T
  V'_cut : Ecut D.tests.rate V' < 8 * D.tests.T
  sub : P₀ ⊆ F
  fixed : ∀ x, g.index x ∉ P₀ → ∀ s, rotSpin (O x) s = s
  move : ∀ x, g.index x ∈ P₀ → rotSpin (O x) (S V x) = S V' x
  agree : ∀ Y ∉ P₀, V Y = V' Y
  centres : ∀ x, g.index x ∉ P₀ → D.centres V x = D.centres V' x
  close : ∀ x, ‖(D.centres V x : Amb 3) - S V x‖ ≤ Real.sqrt (D.tests.kpen * D.tests.δ) / 8
  close' : ∀ x, ‖(D.centres V' x : Amb 3) - S V' x‖ ≤
    Real.sqrt (D.tests.kpen * D.tests.δ) / 8
  bonds : ∀ e : Bond g.fine, g.index e.1 ∈ P₀ ∨ g.index e.tip ∈ P₀ →
    g.index e.1 ∈ F ∧ g.index e.tip ∈ F
  v_pos : 0 < v
  flatσ : v + Real.sqrt (D.tests.kpen * D.tests.δ) / 8 ≤ D.tests.σ
  flatδ : (v + Real.sqrt (D.tests.kpen * D.tests.δ) / 8)^2 / 2 ≤ D.tests.kpen * D.tests.δ

namespace PairFacts

variable {D : ConditionalData g 2} {p : StepData g.X g.Y g.Y g.TestLabel 3}
  {S : Config g.Y 3 → Config g.X 3} {V V' : Config g.Y 3} {P₀ F : Finset g.Y} {v : ℝ}
  {O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3} {C : ℝ} {Q : ℕ} {c₀ cPath θ : ℝ} {alloc : Allocation g}
  (H : PairFacts D p S V V' P₀ F v O C Q c₀ cPath θ alloc)
  {χ : PassProfile (1/2) 1} {q : Config g.X 3} {γ : p.Collection}

include H

omit [LinearOrder g.TestLabel] H in
theorem rot_eq (hfix : ∀ x, g.index x ∉ P₀ → ∀ s, rotSpin (O x) s = s)
    (r : Config g.X 3) (x : g.X) (hx : g.index x ∉ P₀) : rotField O r x = r x :=
  hfix x hx (r x)

theorem dist_move (r : Config g.X 3) (x : g.X) (hx : g.index x ∈ P₀) :
    ‖(rotField O r x : Amb 3) - S V' x‖ = ‖(r x : Amb 3) - S V x‖ := by
  rw [← H.move x hx]
  exact norm_rotField_sub O r (S V) x

/-- The residual penalty and the walls are flat or unchanged under the rotation. -/
theorem residual_same (hc : 0 < DelJointCut p F (S V) χ v (q, γ)) (x : g.X) :
    (residualChord q (D.centres V) x = residualChord (rotField O q) (D.centres V') x) ∨
      (residualChord q (D.centres V) x ≤ v + Real.sqrt (D.tests.kpen * D.tests.δ) / 8 ∧
        residualChord (rotField O q) (D.centres V') x ≤
          v + Real.sqrt (D.tests.kpen * D.tests.δ) / 8) := by
  by_cases hx : g.index x ∈ P₀
  swap
  · left
    unfold residualChord
    rw [rot_eq H.fixed q x hx, H.centres x hx]
  right
  have hd := (cut_pos p F (S V) χ H.v_pos (q, γ) hc).2 x (H.sub hx)
  rw [dist_spin] at hd
  change ‖(q x : Amb 3) - S V x‖ < v at hd
  constructor
  · unfold residualChord
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S V x : Amb 3) _).trans ?_
    have h := H.close x
    rw [norm_sub_rev] at h
    linarith
  · unfold residualChord
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S V' x : Amb 3) _).trans ?_
    have h := H.close' x
    rw [norm_sub_rev] at h
    rw [H.dist_move q x hx]
    linarith

theorem xi_same (hc : 0 < DelJointCut p F (S V) χ v (q, γ)) :
    ∏ x, D.tests.ξ (residualChord q (D.centres V) x) =
      ∏ x, D.tests.ξ (residualChord (rotField O q) (D.centres V') x) := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have hflat : ∀ r : ℝ, 0 ≤ r → r ≤ v + Real.sqrt (D.tests.kpen * D.tests.δ) / 8 →
      D.tests.ξ r = 1 := by
    intro r h0 hr
    have h1 : r ≤ D.tests.σ := hr.trans H.flatσ
    have h2 : r^2 ≤ D.tests.σ^2 := pow_le_pow_left₀ h0 h1 2
    have h3 : 0 < D.tests.σ^2 := by positivity
    have h4 : r^2 / 2 < 2 * D.tests.σ^2 := by linarith
    have hw : D.tests.wall (r^2 / 2) = 0 :=
      H.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (by linarith)
    unfold Tests.ξ
    rw [ite_eq_left h4, hw, neg_zero, Real.exp_zero]
  refine Finset.prod_congr rfl fun x _ => ?_
  rcases H.residual_same hc x with h | ⟨h1, h2⟩
  · rw [h]
  · rw [hflat (residualChord q (D.centres V) x) (norm_nonneg _) h1,
      hflat (residualChord (rotField O q) (D.centres V') x) (norm_nonneg _) h2]

theorem Dres_same (hc : 0 < DelJointCut p F (S V) χ v (q, γ)) :
    D.tests.Dres q (D.centres V) = D.tests.Dres (rotField O q) (D.centres V') := by
  have hkδ : 0 < D.tests.kpen * D.tests.δ :=
    mul_pos H.valid.2.1 H.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hflat : ∀ r : ℝ, 0 ≤ r → r ≤ v + Real.sqrt (D.tests.kpen * D.tests.δ) / 8 →
      D.tests.B (D.tests.kpen * D.tests.δ) r = 0 := by
    intro r h0 hr
    have h1 : r^2 / 2 ≤ D.tests.kpen * D.tests.δ := by
      refine le_trans ?_ H.flatδ
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hr 2) two_pos.le
    unfold Tests.B penalty
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le (by positivity)] at hu
    have hg : growth (fun w => 1 - D.tests.penProfile.f w) (u / (D.tests.kpen * D.tests.δ)) =
        1 := by
      unfold growth
      have h2 : u / (D.tests.kpen * D.tests.δ) ≤ 1 := by
        rw [div_le_one hkδ]; exact hu.2.trans h1
      have h3 : 0 ≤ u / (D.tests.kpen * D.tests.δ) := div_nonneg hu.1.le hkδ.le
      rw [intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun w hw => ?_),
        mul_zero, Real.exp_zero]
      rw [Set.uIoc_of_le h3] at hw
      dsimp only
      rw [D.tests.penProfile.one w (hw.2.trans h2), sub_self, zero_div]
    rw [hg, sub_self]
  unfold Tests.Dres
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases H.residual_same hc x with h | ⟨h1, h2⟩
  · rw [h]
  · rw [hflat (residualChord q (D.centres V) x) (norm_nonneg _) h1,
      hflat (residualChord (rotField O q) (D.centres V') x) (norm_nonneg _) h2]

/-- The histories commute with the change of the fields. -/
theorem undo_eq (hγ : Collection.Valid p.cap γ)
    (hd : ∀ a ∈ memberList γ, Disjoint a.sites F) (r : Config g.X 3) :
    Collection.undo γ (rotField O r, V') =
      (rotField O (Collection.undo γ (r, V)).1,
        fun Y => if Y ∈ P₀ then V' Y else (Collection.undo γ (r, V)).2 Y) := by
  set a : g.X → Sph 3 → Sph 3 := fun x => rotSpin (O x) with ha
  set c : g.Y → Sph 3 → Sph 3 := fun Y s => if Y ∈ P₀ then V' Y else s with hc
  have hs : Supported p P₀ a c := by
    refine ⟨fun x hx s => ?_, fun Y hY s => ?_⟩
    · rw [H.step.1] at hx
      exact H.fixed x hx s
    · rw [H.step.2.1] at hY
      exact ite_eq_right hY
  have h0 : (rotField O r, V') = sitewise a c (r, V) := by
    refine Prod.ext rfl (funext fun Y => ?_)
    change V' Y = if Y ∈ P₀ then V' Y else V Y
    split_ifs with h
    · rfl
    · exact (H.agree Y h).symm
  rw [h0, collection_undo_sitewise hs H.rules.locality hγ
    (fun a ha => Finset.disjoint_of_subset_right H.sub (hd a ha))]
  rfl

/-- The histories leave the blocks of `F` alone. -/
theorem undo_fine (hγ : Collection.Valid p.cap γ)
    (hd : ∀ a ∈ memberList γ, Disjoint a.sites F) (r : State g.X g.Y 3) (x : g.X)
    (hx : g.index x ∈ F) : (Collection.undo γ r).1 x = r.1 x := by
  refine collection_undo_eq H.rules.locality hγ (Sum.inl x) (fun a ha h => ?_) r
  have hb : p.blockOf (Sum.inl x) = g.index x := congrFun H.step.1 x
  rw [hb] at h
  exact Finset.disjoint_left.1 (hd a ha) h hx

theorem undo_coarse (hγ : Collection.Valid p.cap γ)
    (hd : ∀ a ∈ memberList γ, Disjoint a.sites F) (r : State g.X g.Y 3) (Y : g.Y)
    (hY : Y ∈ F) : (Collection.undo γ r).2 Y = r.2 Y := by
  refine collection_undo_eq H.rules.locality hγ (Sum.inr Y) (fun a ha h => ?_) r
  have hb : p.blockOf (Sum.inr Y) = Y := congrFun H.step.2.1 Y
  rw [hb] at h
  exact Finset.disjoint_left.1 (hd a ha) h hY

/-- All terms of the history energy but the incoming one cancel. -/
theorem energy_identity (hγ : Collection.Valid p.cap γ)
    (hd : ∀ a ∈ memberList γ, Disjoint a.sites F) {X : Config g.X 3} {X₂ : Config g.Y 3}
    (hX : Collection.undo γ (q, V) = (X, X₂)) :
    g.Aincoming D.φ D.tests D.incoming.U
          (rotField O X, fun Y => if Y ∈ P₀ then V' Y else X₂ Y) +
        g.Aincoming D.φ D.tests D.incoming.U (q, V) +
        D.incoming.U X + D.incoming.U (rotField O q) =
      g.Aincoming D.φ D.tests D.incoming.U (rotField O q, V') +
        g.Aincoming D.φ D.tests D.incoming.U (X, X₂) +
        D.incoming.U (rotField O X) + D.incoming.U q := by
  have hfine : ∀ x, g.index x ∈ F → X x = q x := by
    intro x hx
    have h := H.undo_fine hγ hd (q, V) x hx
    rwa [hX] at h
  have hcoarse : ∀ Y ∈ F, X₂ Y = V Y := by
    intro Y hY
    have h := H.undo_coarse hγ hd (q, V) Y hY
    rwa [hX] at h
  have hV : D.tests.V (rotField O X) + D.tests.V q =
      D.tests.V (rotField O q) + D.tests.V X := by
    unfold Tests.V
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : X e.1 = q e.1 ∧ X e.tip = q e.tip
    · have h1 : chord (rotField O X) e = chord (rotField O q) e := by
        unfold chord rotField
        rw [h.1, h.2]
      have h2 : chord X e = chord q e := by
        unfold chord
        rw [h.1, h.2]
      rw [h1, h2]
    · have hout : g.index e.1 ∉ P₀ ∧ g.index e.tip ∉ P₀ := by
        by_contra h0
        have h1 : g.index e.1 ∈ P₀ ∨ g.index e.tip ∈ P₀ := by
          rcases not_and_or.1 h0 with h2 | h2
          · exact Or.inl (not_not.1 h2)
          · exact Or.inr (not_not.1 h2)
        obtain ⟨h2, h3⟩ := H.bonds e h1
        exact h ⟨hfine _ h2, hfine _ h3⟩
      have h1 : chord (rotField O X) e = chord X e := by
        unfold chord
        rw [rot_eq H.fixed X _ hout.1, rot_eq H.fixed X _ hout.2]
      have h2 : chord (rotField O q) e = chord q e := by
        unfold chord
        rw [rot_eq H.fixed q _ hout.1, rot_eq H.fixed q _ hout.2]
      rw [h1, h2, add_comm]
  have hN : ∀ f : ℝ → ℝ,
      ∑ Y, f (g.noiseChord D.φ (rotField O X) (fun Y => if Y ∈ P₀ then V' Y else X₂ Y) Y) +
          ∑ Y, f (g.noiseChord D.φ q V Y) =
        ∑ Y, f (g.noiseChord D.φ (rotField O q) V' Y) + ∑ Y, f (g.noiseChord D.φ X X₂ Y) := by
    intro f
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hY : Y ∈ P₀
    · have h1 : g.noiseChord D.φ (rotField O X) (fun Y => if Y ∈ P₀ then V' Y else X₂ Y) Y =
          g.noiseChord D.φ (rotField O q) V' Y := by
        refine noiseChord_congr _ _ _ _ Y (fun x hx => ?_) (ite_eq_left hY)
        unfold rotField
        rw [hfine x (H.sub (hx ▸ hY))]
      have h2 : g.noiseChord D.φ X X₂ Y = g.noiseChord D.φ q V Y :=
        noiseChord_congr _ _ _ _ Y (fun x hx => hfine x (H.sub (hx ▸ hY)))
          (hcoarse Y (H.sub hY))
      rw [h1, h2]
    · have h1 : g.noiseChord D.φ (rotField O X) (fun Y => if Y ∈ P₀ then V' Y else X₂ Y) Y =
          g.noiseChord D.φ X X₂ Y :=
        noiseChord_congr _ _ _ _ Y (fun x hx => rot_eq H.fixed X x (hx ▸ hY)) (ite_eq_right hY)
      have h2 : g.noiseChord D.φ (rotField O q) V' Y = g.noiseChord D.φ q V Y :=
        noiseChord_congr _ _ _ _ Y (fun x hx => rot_eq H.fixed q x (hx ▸ hY))
          (H.agree Y hY).symm
      rw [h1, h2, add_comm]
  have hW := hN (fun t => t^2 / 2)
  have hNz := congrArg (D.tests.ζ * ·) (hN (fun t => D.tests.B (D.tests.h * D.tests.δ) t))
  simp only [mul_add] at hNz
  unfold Grid.Aincoming Grid.Wzero Grid.Nzero
  dsimp only
  linarith

/-- The history weights at the two states differ by the increment of the incoming
energy only. -/
theorem weight_identity (hd : ∀ a ∈ memberList γ, Disjoint a.sites F)
    (hr : (q, V) ∈ p.output) (hr' : (rotField O q, V') ∈ p.output)
    (hq : q ∈ chart D.tests.τ) (hq' : rotField O q ∈ chart D.tests.τ) :
    p.weight ∅ (q, V) γ = p.weight ∅ (rotField O q, V') γ *
      Real.exp (D.b * ((D.incoming.U (rotField O (Collection.undo γ (q, V)).1) -
          D.incoming.U (rotField O q)) -
        (D.incoming.U (Collection.undo γ (q, V)).1 - D.incoming.U q))) := by
  have hch : ∀ r : State g.X g.Y 3, r ∈ p.chart ↔ r.1 ∈ chart D.tests.τ := by
    intro r; rw [H.step.2.2.2.1]; rfl
  have hfix : Supported p P₀ (fun x => rotSpin (O x))
      (fun Y s => if Y ∈ P₀ then V' Y else s) := by
    refine ⟨fun x hx s => ?_, fun Y hY s => ?_⟩
    · rw [H.step.1] at hx
      exact H.fixed x hx s
    · rw [H.step.2.1] at hY
      exact ite_eq_right hY
  have hst : (rotField O q, V') =
      sitewise (fun x => rotSpin (O x)) (fun Y s => if Y ∈ P₀ then V' Y else s) (q, V) := by
    refine Prod.ext rfl (funext fun Y => ?_)
    change V' Y = if Y ∈ P₀ then V' Y else V Y
    split_ifs with h
    · rfl
    · exact (H.agree Y h).symm
  have hlw : ∀ a ∈ memberList γ, Collection.Valid p.cap γ →
      p.localWeight a (rotField O q, V') = p.localWeight a (q, V) := by
    intro a ha hγ
    rw [hst]
    exact localWeight_sitewise H.rules hfix (history_of_mem hγ ha)
      (Finset.disjoint_of_subset_right H.sub (hd a ha)) (q, V)
  have hact : p.active ∅ (q, V) γ ↔ p.active ∅ (rotField O q, V') γ := by
    unfold StepData.active
    constructor
    · rintro ⟨-, hγ, h⟩
      exact ⟨(hch _).2 hq', hγ, fun a ha => ⟨(h a ha).1, by rw [hlw a ha hγ]; exact (h a ha).2⟩⟩
    · rintro ⟨-, hγ, h⟩
      exact ⟨(hch _).2 hq, hγ, fun a ha => ⟨(h a ha).1, by rw [← hlw a ha hγ]; exact (h a ha).2⟩⟩
  unfold StepData.weight
  by_cases h : p.active ∅ (q, V) γ
  swap
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hact.2 h')), zero_mul]
  have h' := hact.1 h
  have hγ := h.2.1
  rw [ite_eq_left h, ite_eq_left h']
  have hprod : ((memberList γ).map fun a => p.localWeight a (rotField O q, V')) =
      (memberList γ).map fun a => p.localWeight a (q, V) :=
    List.map_congr_left fun a ha => hlw a ha hγ
  rw [hprod, mul_right_comm, ← Real.exp_add]
  congr 2
  obtain ⟨X, X₂, hX⟩ : ∃ X X₂, Collection.undo γ (q, V) = (X, X₂) := ⟨_, _, rfl⟩
  have hX' := H.undo_eq hγ hd q
  rw [hX] at hX'
  have hm := H.support _ hr γ h
  have hm' := H.support _ hr' γ h'
  rw [hX] at hm
  rw [hX'] at hm'
  have hE : ∀ r : State g.X g.Y 3, r ∈ p.chart →
      p.energy r = g.Aincoming D.φ D.tests D.incoming.U r := H.step.2.2.2.2.2.2.1
  have hid := H.energy_identity hγ hd hX
  unfold StepData.exponent
  rw [hX, hX', hE _ hm, hE _ hm', hE _ ((hch (q, V)).2 hq),
    hE _ ((hch (rotField O q, V')).2 hq'), H.b]
  dsimp only
  linear_combination p.b * hid

/-- A nonzero product of the wall factors puts the field on the output domain. -/
theorem output_of_xi {W : Config g.Y 3} (hW : W ∈ chart D.tests.τ)
    (hcut : Ecut D.tests.rate W < 8 * D.tests.T) (r : Config g.X 3)
    (h : ∏ x, D.tests.ξ (residualChord r (D.centres W) x) ≠ 0) :
    r ∈ chart (D.tests.τ / 4) ∧ (r, W) ∈ p.output := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have hres : ∀ x, residualChord r (D.centres W) x ≤ 2 * D.tests.σ := by
    intro x
    have h0 := Finset.prod_ne_zero_iff.1 h x (Finset.mem_univ x)
    unfold Tests.ξ at h0
    split_ifs at h0 with h1
    · have h2 : (residualChord r (D.centres W) x)^2 < (2 * D.tests.σ)^2 := by
        rw [mul_pow]; linarith
      exact (abs_lt_of_sq_lt_sq h2 (by positivity)).le.trans' (le_abs_self _)
    · exact absurd rfl h0
  refine ⟨(H.step.2.2.2.2.2.2.2.2.2.2.2.1 W hW r hres).1, ?_⟩
  rw [H.step.2.2.2.2.2.1]
  exact ⟨hcut, hres⟩

theorem mono_chart {r : Config g.X 3} (hr : r ∈ chart (D.tests.τ / 4)) :
    r ∈ chart D.tests.τ := by
  have hτ : 0 < D.tests.τ := H.valid.2.2.2.2.1
  exact fun e => (hr e).trans_le (by linarith)

/-- The ratio of the two joint densities on the restriction. -/
theorem density_identity (hc : 0 < DelJointCut p F (S V) χ v (q, γ))
    (T : Config g.X 3 ≃ Config g.X 3) (hT : ∀ r, T r = rotField O r)
    (hI : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)
    (hI' : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V') :
    jointDensity D p V (q, γ) = jointDensity D p V' (rotField O q, γ) *
      ENNReal.ofReal (Real.exp
        (Real.log (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V') -
          Real.log (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) +
          D.b * DelTransportIncrement D p V V' T (q, γ))) := by
  have hd := (cut_pos p F (S V) χ H.v_pos (q, γ) hc).1
  have hxi := H.xi_same hc
  by_cases h0 : ∏ x, D.tests.ξ (residualChord q (D.centres V) x) = 0
  · have h1 : g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V = 0 := by
      unfold Grid.regularIntegrand
      rw [h0, mul_zero]
    have h2 : g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z (rotField O q) V' =
        0 := by
      unfold Grid.regularIntegrand
      rw [← hxi, h0, mul_zero]
    unfold jointDensity
    simp only [h1, h2, zero_div, ENNReal.ofReal_zero, zero_mul, ite_self]
  obtain ⟨hq4, hout⟩ := H.output_of_xi H.V_mem H.V_cut q h0
  obtain ⟨hTq4, hout'⟩ := H.output_of_xi H.V'_mem H.V'_cut (rotField O q) (hxi ▸ h0)
  have hq := H.mono_chart hq4
  have hTq := H.mono_chart hTq4
  have hch : ∀ r : State g.X g.Y 3, r ∈ p.chart ↔ r.1 ∈ chart D.tests.τ := by
    intro r; rw [H.step.2.2.2.1]; rfl
  have hw := H.weight_identity hd hout hout' hq hTq
  by_cases ha : p.active ∅ (q, V) γ
  swap
  · have h1 : p.weight ∅ (q, V) γ = 0 := by
      unfold StepData.weight
      exact ite_eq_right ha
    have h2 : p.weight ∅ (rotField O q, V') γ = 0 := by
      rw [h1] at hw
      exact (mul_eq_zero.1 hw.symm).resolve_right (Real.exp_pos _).ne'
    unfold jointDensity
    simp only [h1, h2, zero_div, ENNReal.ofReal_zero, mul_zero, ite_self, zero_mul]
  have hγ := ha.2.1
  have hmX := H.support _ hout γ ha
  have hX : (Collection.undo γ (q, V)).1 ∈ chart D.tests.τ := (hch _).1 hmX
  have ha' : p.active ∅ (rotField O q, V') γ := by
    by_contra h
    have h1 : p.weight ∅ (rotField O q, V') γ = 0 := by
      unfold StepData.weight
      exact ite_eq_right h
    have h2 : 0 < p.weight ∅ (q, V) γ := by
      unfold StepData.weight
      rw [ite_eq_left ha]
      refine mul_pos (Real.exp_pos _) (List.prod_pos ?_)
      intro y hy
      obtain ⟨a, ha1, rfl⟩ := List.mem_map.1 hy
      exact (ha.2.2 a ha1).2
    rw [hw, h1, zero_mul] at h2
    exact lt_irrefl _ h2
  have hTX : rotField O (Collection.undo γ (q, V)).1 ∈ chart D.tests.τ := by
    have h := (hch _).1 (H.support _ hout' γ ha')
    rwa [H.undo_eq hγ hd q] at h
  have hinc : DelTransportIncrement D p V V' T (q, γ) =
      D.incoming.U (rotField O (Collection.undo γ (q, V)).1) -
        D.incoming.U (Collection.undo γ (q, V)).1 +
        g.Wzero D.φ (rotField O q) V' - g.Wzero D.φ q V := by
    unfold DelTransportIncrement
    dsimp only
    rw [hT, hT, ite_eq_left ⟨hX, hTX⟩]
  have hZ : ∀ r : State g.X g.Y 3, p.Z ∅ r = D.Z r := fun r => congrFun H.Z r
  have hZ0 : D.Z (q, V) ≠ 0 := by
    rw [← hZ]; exact (H.Z_pos _ ((hch (q, V)).2 hq)).ne'
  have hZ1 : D.Z (rotField O q, V') ≠ 0 := by
    rw [← hZ]; exact (H.Z_pos _ ((hch (rotField O q, V')).2 hTq)).ne'
  unfold jointDensity
  rw [ite_eq_left hq, ite_eq_left hTq, ← ENNReal.ofReal_mul' (div_nonneg ?_ ?_),
    ← ENNReal.ofReal_mul' (div_nonneg ?_ ?_), ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
  rotate_left
  · have h2 : 0 ≤ p.weight ∅ (rotField O q, V') γ := by
      unfold StepData.weight
      rw [ite_eq_left ha']
      refine mul_nonneg (Real.exp_pos _).le (List.prod_nonneg fun y hy => ?_)
      obtain ⟨a, ha1, rfl⟩ := List.mem_map.1 hy
      exact (ha'.2.2 a ha1).2.le
    exact h2
  · exact (H.Z_pos _ ((hch (rotField O q, V')).2 hTq)).le
  · have h2 : 0 ≤ p.weight ∅ (q, V) γ := by
      rw [hw]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      unfold StepData.weight
      rw [ite_eq_left ha']
      refine mul_nonneg (Real.exp_pos _).le (List.prod_nonneg fun y hy => ?_)
      obtain ⟨a, ha1, rfl⟩ := List.mem_map.1 hy
      exact (ha'.2.2 a ha1).2.le
    exact h2
  · exact (H.Z_pos _ ((hch (q, V)).2 hq)).le
  congr 1
  rw [hZ, hZ, hw, hinc, Real.exp_add, Real.exp_sub, Real.exp_log hI, Real.exp_log hI']
  unfold Grid.regularIntegrand
  rw [← hxi, ← H.Dres_same hc]
  have hexp : Real.exp (-D.b * (D.incoming.U q + g.Wzero D.φ q V +
          D.tests.Dres q (D.centres V))) *
        Real.exp (D.b * ((D.incoming.U (rotField O (Collection.undo γ (q, V)).1) -
            D.incoming.U (rotField O q)) -
          (D.incoming.U (Collection.undo γ (q, V)).1 - D.incoming.U q))) =
      Real.exp (-D.b * (D.incoming.U (rotField O q) + g.Wzero D.φ (rotField O q) V' +
          D.tests.Dres q (D.centres V))) *
        Real.exp (D.b * (D.incoming.U (rotField O (Collection.undo γ (q, V)).1) -
          D.incoming.U (Collection.undo γ (q, V)).1 +
          g.Wzero D.φ (rotField O q) V' - g.Wzero D.φ q V)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hI0 := hI.ne'
  have hI1 := hI'.ne'
  field_simp
  simp only [neg_mul] at hexp ⊢
  linear_combination (p.weight ∅ (rotField O q, V') γ) * hexp

end PairFacts

end SigmaModel.DelReverseDensity
