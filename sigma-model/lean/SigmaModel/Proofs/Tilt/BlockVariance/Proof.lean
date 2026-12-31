module

public import SigmaModel.Statements.Tilt.Growth
import SigmaModel.Proofs.Compact.Margins.Grid
import SigmaModel.Proofs.Tilt.BlockVariance.FreeClass
import SigmaModel.Proofs.Tilt.BlockVariance.Variance

/-!
# TiltBlockVariance

u.tilt.blockvar, P2:L5453–5463: the covariance within a block of the reference grid.

The constant `Cstar` is `C + 4 B L₁²`, where `C` and `L₁` depend on the bump only. For `L ≥ L₁`
and large strength the free tower of the rules lies in a class fixed by the bump, and the
comparison with the free Green function gives both bounds. For `L < L₁`, and for the finitely
many small strengths at large `L`, the entry bound `|C x y| ≤ B L²` of the observation bounds
suffices; in the second case it is absorbed by `CL / b`.
-/

public section

namespace SigmaModel.TiltBlockVariance

open Compact Stiff SigmaModel.Pred
open scoped Matrix

/-- Both bounds from an entry bound of the covariance and normalised nonnegative weights. -/
private theorem of_entry_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (V : Matrix X X ℝ) (Q : Matrix Y X ℝ) {M : ℝ} (hV : ∀ x y, |V x y| ≤ M)
    (hQ : ∀ y x, 0 ≤ Q y x) (hQ1 : ∀ y, ∑ x, Q y x = 1) :
    (∀ x y, V x x + V y y - 2 * V x y ≤ 4 * M) ∧
      ∀ y, (∑ x, Q y x * V x x) - (Q * V * Q.transpose) y y ≤ 4 * M := by
  have hlo : ∀ x y, -M ≤ V x y := fun x y => (abs_le.mp (hV x y)).1
  have hup : ∀ x y, V x y ≤ M := fun x y => (abs_le.mp (hV x y)).2
  refine ⟨fun x y => by linarith [hup x x, hup y y, hlo x y], fun y => ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hV (Classical.choice (not_isEmpty_iff.mp fun h => by
    simpa using hQ1 y)) (Classical.choice (not_isEmpty_iff.mp fun h => by simpa using hQ1 y)))
  have hdiag : ∑ x, Q y x * V x x ≤ M := by
    calc
      _ ≤ ∑ x, Q y x * M :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hup x x) (hQ y x)
      _ = M := by rw [← Finset.sum_mul, hQ1, one_mul]
  have hrow : ∀ z, -M ≤ (Q * V) y z := by
    intro z
    calc
      -M = ∑ x, Q y x * (-M) := by rw [← Finset.sum_mul, hQ1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlo x z) (hQ y x)
  have hoff : -M ≤ (Q * V * Q.transpose) y y := by
    calc
      -M = ∑ z, (-M) * Q y z := by rw [← Finset.mul_sum, hQ1, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hrow z) (hQ y z)
  linarith

/-- The reference grids have equal blocks and at least four of them in each direction. -/
private theorem reference_grid (s : Schedule) (hs : s.Valid) (i : Fin s.J) :
    (s.grid hs true i).remainder = 0 ∧ 4 ≤ (s.grid hs true i).coarse := by
  have hmesh : 0 < s.mesh := hs.2.2.2.1
  have hL : 0 < s.L := lt_of_lt_of_le two_pos hs.2.1
  let m := referenceTerminal s.mesh s.R s.J s.L
  have hm : 4 ≤ m := by
    let a := 4 * (side s.L s.R s.J + 1) + s.mesh - 1
    have h1 : s.mesh * (a / s.mesh) + a % s.mesh = a := Nat.div_add_mod a s.mesh
    have h2 : a % s.mesh < s.mesh := Nat.mod_lt a hmesh
    change 4 ≤ s.mesh * (a / s.mesh)
    omega
  have hfine : (s.grid hs true i).fine = m * s.L ^ (s.J - i.val) := rfl
  have hcoarse : (s.grid hs true i).coarse = m * s.L ^ (s.J - (i.val + 1)) := rfl
  constructor
  · have h : (s.grid hs true i).fine = s.L * (s.grid hs true i).coarse := by
      rw [hfine, hcoarse, show s.J - i.val = s.J - (i.val + 1) + 1 by omega, pow_succ]
      ring
    change (s.grid hs true i).fine - s.L * (s.grid hs true i).coarse = 0
    rw [h, Nat.sub_self]
  · rw [hcoarse]
    exact hm.trans (Nat.le_mul_of_pos_right m (pow_pos hL _))

/-- A bound of the reference comparison holds on every narrower strip, with any class of forms
which contains the free kernel. -/
private theorem reference_bound_narrow {F F' : FormClass} {h h' C b : ℝ} {κ κ₀ : Lattice → ℝ}
    (H : ReferenceBound F h C b κ κ₀) (hF : IsForm F' κ₀) (hh : h' ≤ h) :
    ReferenceBound F' h' C b κ κ₀ := by
  obtain ⟨_, h₀, h₁, hz, ht, hn⟩ := H
  have hw : ∀ (k : Lattice → ℝ), Summable (fun x => |k x| * Real.exp (h * stepNorm x)) →
      Summable (fun x => |k x| * Real.exp (h' * stepNorm x)) := fun k hk =>
    hk.of_nonneg_of_le (fun _ => by positivity) fun x =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))) (abs_nonneg _)
  refine ⟨hF, hw κ₀ h₀, hw κ h₁, hz, ht, le_trans ?_ hn⟩
  unfold driftStripNorm
  exact iSup₂_le fun p hp => le_iSup₂_of_le p (fun a => (hp a).trans_le hh) le_rfl

end SigmaModel.TiltBlockVariance

namespace SigmaModel

open Compact Stiff SigmaModel.Pred SigmaModel.Tilt TiltBlockVariance
open scoped Matrix

theorem TiltBlockVariance.proof : TiltBlockVariance.Stmt := by
  intro n _ φ hφ B aPred hB haPred
  obtain ⟨F, ℓ₀, hclass⟩ := free_tower_class φ hφ
  obtain ⟨C, hC, href⟩ := reference_variance φ hφ F
  let L₁ := max ℓ₀ 10
  have hL₁ : 0 < (L₁ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_max_right ℓ₀ 10)
  refine ⟨C + 4 * B * (L₁ : ℝ) ^ 2, by positivity, ?_⟩
  intro L hL2 _ core _ hcL _ hcB _
  have hlog : 0 ≤ Real.log L / (2 * Real.pi) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))) (by positivity)
  -- the entry bound of the observation bounds gives both estimates at all strengths
  have htriv : ∀ r : Cal.Rules, r.toRuleCore = core → r.Valid →
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D → ∀ i : Fin s.J,
        let g := s.grid hs true i
        let V := g.C φ (D.K true i.castSucc)
        (∀ z z' : g.X, V z z + V z' z' - 2 * V z z' ≤ 4 * (B * (L : ℝ) ^ 2)) ∧
          ∀ y : g.Y, (∑ z, g.Q φ y z * V z z) -
            (∑ z, ∑ z', g.Q φ y z * V z z' * g.Q φ y z') ≤ 4 * (B * (L : ℝ) ^ 2) := by
    intro r hr hv s hs D hD i g V
    subst hr
    have hobs := hD.2.2.2.2.2.2.2.2.1 true i
    have hrφ : IsBump r.φ := hv.2.2.2.1
    have hsL : s.L = L := hD.2.1.trans hcL
    have hg : g.Legal := hobs.1
    have hgL : 10 ≤ g.L := by
      change 10 ≤ s.L
      rw [hD.2.1]
      exact hv.2.1
    have hrφ' : r.φ = φ := by assumption
    have hentry : ∀ x y : g.X, |V x y| ≤ B * (L : ℝ) ^ 2 := by
      intro x y
      have h : |g.C r.φ (D.K true i.castSucc) x y| ≤
          r.B * (g.L : ℝ) ^ 2 * Real.exp (-r.aPred * siteDist x y / g.L) :=
        hobs.2.2.2.2.2.2.2.1 x y
      rw [hrφ', hcB, show g.L = L from hsL] at h
      refine h.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_))
      have ha : 0 < r.aPred := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Nat.cast_nonneg _)
    obtain ⟨h1, h2⟩ := of_entry_bound V (g.Q φ) hentry
      (fun y x => CompactMargins.Q_nonneg g hφ y x)
      (fun y => CompactMargins.Q_sum g hg hgL hφ y)
    refine ⟨h1, fun y => le_of_eq_of_le ?_ (h2 y)⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun z z' => g.Q φ y z * V z z' * g.Q φ y z')]
  by_cases hbig : L₁ ≤ L ∧ 0 < core.h ∧ 0 < core.CL
  · obtain ⟨hLL, hh, hCL⟩ := hbig
    have hrate := F.rate_pos
    let h := min core.h (F.rate / 5)
    have hh' : 0 < h := lt_min hh (by positivity)
    have hhF : h < F.rate / 4 := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨C', b₀, hC', hb₀, href'⟩ :=
      href h hh' hhF L ((le_max_right _ _).trans hLL) core.CL hCL
    have hb₀' : 0 < b₀ := zero_lt_one.trans_le hb₀
    refine ⟨C' + 4 * (B * (L : ℝ) ^ 2) * b₀, by positivity, ?_⟩
    intro r hr hv hfree s hs D hD i
    dsimp only
    have hb : 0 < D.b i.val :=
      zero_lt_one.trans_le (hs.2.2.2.2.1.trans (hD.2.2.2.2.2.2.2.2.2.1.2.2.1 i.val i.isLt.le))
    have hrest : 0 ≤ 4 * (B * (L : ℝ) ^ 2) * b₀ := by positivity
    have hsplit : C' / D.b i.val ≤ (C' + 4 * (B * (L : ℝ) ^ 2) * b₀) / D.b i.val :=
      div_le_div_of_nonneg_right (by linarith) hb.le
    have hCstar : C ≤ C + 4 * B * (L₁ : ℝ) ^ 2 := by
      have : 0 ≤ 4 * B * (L₁ : ℝ) ^ 2 := by positivity
      linarith
    by_cases hlarge : b₀ ≤ D.b i.val
    · have hlev := hD.2.2.2.2.2.2.2.1 i.castSucc
      have hrL : r.L = L := (congrArg Cal.RuleCore.L hr).trans hcL
      have hrφ : r.φ = φ := by subst hr; assumption
      obtain ⟨hκ0, _, C₀, hT⟩ := hfree
      rw [hrφ, hrL] at hT
      have hform := hclass L ((le_max_left _ _).trans hLL) r.κ₀ C₀ hκ0 hT i.val
      have hrh : r.h = core.h := congrArg Cal.RuleCore.h hr
      have hrCL : r.CL = core.CL := congrArg Cal.RuleCore.CL hr
      have hbound : ReferenceBound F h core.CL (D.b i.val) (D.κ i.castSucc) (r.κ₀ i.val) := by
        rw [← hrCL]
        exact reference_bound_narrow hlev.2.2.1 hform ((min_le_left _ _).trans hrh.ge)
      have hgrid := reference_grid s hs i
      have hgleg : (s.grid hs true i).Legal := (hD.2.2.2.2.2.2.2.2.1 true i).1
      have hgL : (s.grid hs true i).L = L := hD.2.1.trans hrL
      have hres := href' _ _ _ hlarge hbound _ hgleg hgL hgrid.1 hgrid.2
      have hK : D.K true i.castSucc = planeFold (s.grid hs true i).fine
          (convKer (D.κ i.castSucc)) := hlev.2.2.2.1
      rw [← hK] at hres
      obtain ⟨hpair, hvar⟩ := hres
      refine ⟨fun z z' hz => ?_, fun y => ?_⟩
      · have h1 := hpair z z' hz.le
        have h2 : 0 ≤ (C' + 4 * (B * (L : ℝ) ^ 2) * b₀) / D.b i.val :=
          div_nonneg (by linarith) hb.le
        exact h1.trans (by linarith)
      · refine le_of_eq_of_le ?_ ((hvar y).trans (by linarith))
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        congr 1
        exact Finset.sum_comm
    · have h4 : 4 * (B * (L : ℝ) ^ 2) ≤ (C' + 4 * (B * (L : ℝ) ^ 2) * b₀) / D.b i.val := by
        rw [le_div_iff₀ hb]
        have := mul_le_mul_of_nonneg_left (le_of_not_ge hlarge)
          (show 0 ≤ 4 * (B * (L : ℝ) ^ 2) by positivity)
        linarith
      obtain ⟨h1, h2⟩ := htriv r hr hv s hs D hD i
      have h0 : 0 ≤ C + 4 * B * (L₁ : ℝ) ^ 2 := by positivity
      exact ⟨fun z z' _ => (h1 z z').trans (by linarith),
        fun y => (h2 y).trans (by linarith)⟩
  · refine ⟨1, one_pos, ?_⟩
    intro r hr hv _ s hs D hD i
    dsimp only
    have hb : 0 < D.b i.val :=
      zero_lt_one.trans_le (hs.2.2.2.2.1.trans (hD.2.2.2.2.2.2.2.2.2.1.2.2.1 i.val i.isLt.le))
    have hsmall : L ≤ L₁ := by
      refine (lt_of_not_ge fun h => hbig ⟨h, ?_, ?_⟩).le
      · rw [← hr]
        exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [← hr]
        exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h4 : 4 * (B * (L : ℝ) ^ 2) ≤ C + 4 * B * (L₁ : ℝ) ^ 2 := by
      have : (L : ℝ) ^ 2 ≤ (L₁ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsmall) 2
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * B by positivity)
      linarith
    have hCL : 0 ≤ 1 / D.b i.val := by positivity
    obtain ⟨h1, h2⟩ := htriv r hr hv s hs D hD i
    exact ⟨fun z z' _ => (h1 z z').trans (by linarith),
      fun y => (h2 y).trans (by linarith)⟩

end SigmaModel
