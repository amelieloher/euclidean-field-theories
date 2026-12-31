module

public import YMFlow.M3.Statements.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.LatticeSym.RS1

/-!
# l.twovertices, helper: the joint sites, cell points, shifts and configurations

The coarse translations move the positions of the joint sites by `u` and their cell points by `u`, and keep the
length, the direction and the colours; `cfgDist` is shift invariant. The configurations are in bijection with the
pairs (cell point, configuration of cell point `0`) (`cfgEquiv`). The Euclidean norm `enorm4` is a norm. The types
`sType b s` of the joint sites take finitely many values. (Partly after Compositions/Sites.lean.)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-! ## The Euclidean norm -/

theorem enorm4_sub_le (x y : Dir → ℝ) : enorm4 (x - y) ≤ enorm4 x + enorm4 y := by
  rw [sub_eq_add_neg]
  exact (Lib.Taylor.enorm4_add_le _ _).trans (by rw [Lib.Taylor.enorm4_neg])

theorem enorm4_smul (c : ℝ) (x : Dir → ℝ) : enorm4 (c • x) = |c| * enorm4 x := by
  simp only [Lib.Taylor.enorm4_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-! ## Positions and cell points -/

theorem sPos_shift (hb : 1 ≤ b) (u : Pt ℤ) (s : JSite) :
    (jointSiteSites b).pos ((jointSiteSites b).shift u s) = (jointSiteSites b).pos s + ptR u := by
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    positivity
  rcases s with (e | e) | x
  · change (b : ℝ)⁻¹ • midpt (e.1 + coarseZ b u, e.2) = (b : ℝ)⁻¹ • midpt e + ptR u
    rw [Lib.Misc.midpt_shift, Lib.Misc.ptR_coarseZ, smul_add, smul_smul, inv_mul_cancel₀ hb0, one_smul]
  · exact Lib.Misc.midpt_shift e u
  · change (b : ℝ)⁻¹ • ptR (x + coarseZ b u) = (b : ℝ)⁻¹ • ptR x + ptR u
    rw [Lib.Misc.ptR_add, Lib.Misc.ptR_coarseZ, smul_add, smul_smul, inv_mul_cancel₀ hb0, one_smul]

theorem div_shift (hb : 1 ≤ b) (x u : Pt ℤ) :
    (fun k => (x + coarseZ b u) k / (b : ℤ)) = (fun k => x k / (b : ℤ)) + u := by
  funext k
  simp only [Pi.add_apply, coarseZ]
  have : (b : ℤ) ≠ 0 := by omega
  rw [Int.add_mul_ediv_left _ _ this]

theorem sCellPt_shift (hb : 1 ≤ b) (u : Pt ℤ) (s : JSite) :
    sCellPt b ((jointSiteSites b).shift u s) = sCellPt b s + u := by
  rcases s with (e | e) | x
  · exact div_shift hb e.1 u
  · rfl
  · exact div_shift hb x u

theorem sShift_add (u v : Pt ℤ) (s : JSite) :
    (jointSiteSites b).shift u ((jointSiteSites b).shift v s) = (jointSiteSites b).shift (u + v) s := by
  rcases s with (e | e) | x
  · change Sum.inl (Sum.inl ((e.1 + coarseZ b v) + coarseZ b u, e.2)) =
      (Sum.inl (Sum.inl (e.1 + coarseZ b (u + v), e.2)) : JSite)
    rw [Lib.Misc.coarseZ_add, add_comm (coarseZ b u), add_assoc]
  · change Sum.inl (Sum.inr ((e.1 + v) + u, e.2)) = (Sum.inl (Sum.inr (e.1 + (u + v), e.2)) : JSite)
    rw [add_comm u, add_assoc]
  · change Sum.inr ((x + coarseZ b v) + coarseZ b u) = (Sum.inr (x + coarseZ b (u + v)) : JSite)
    rw [Lib.Misc.coarseZ_add, add_comm (coarseZ b u), add_assoc]

theorem sShift_zero (s : JSite) : (jointSiteSites b).shift 0 s = s := by
  rcases s with (e | e) | x
  · change Sum.inl (Sum.inl (e.1 + coarseZ b 0, e.2)) = (Sum.inl (Sum.inl e) : JSite)
    rw [Lib.LatticeSym.pdist_coarse_zero, add_zero]
  · change Sum.inl (Sum.inr (e.1 + 0, e.2)) = (Sum.inl (Sum.inr e) : JSite)
    rw [add_zero]
  · change Sum.inr (x + coarseZ b 0) = (Sum.inr x : JSite)
    rw [Lib.LatticeSym.pdist_coarse_zero, add_zero]

theorem sLen_shift (u : Pt ℤ) (s : JSite) : sLen b ((jointSiteSites b).shift u s) = sLen b s := by
  rcases s with (e | e) | x <;> rfl

theorem sDir_shift (u : Pt ℤ) (s : JSite) : sDir ((jointSiteSites b).shift u s) = sDir s := by
  rcases s with (e | e) | x <;> rfl

theorem sLen_nonneg (s : JSite) : 0 ≤ sLen b s := by
  rcases s with (e | e) | x <;> simp [sLen, jlen]

theorem sLen_le_one (hb : 1 ≤ b) (s : JSite) : sLen b s ≤ 1 := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rcases s with (e | e) | x <;> simp [sLen, jlen]
  exact inv_le_one_of_one_le₀ this

/-! ## Configurations -/

theorem shiftCfg_add {k : ℕ} (u v : Pt ℤ) (c : Fin k → JSlot N) :
    shiftCfg b u (shiftCfg b v c) = shiftCfg b (u + v) c := by
  funext r
  simp only [shiftCfg, sShift_add]

theorem shiftCfg_zero {k : ℕ} (c : Fin k → JSlot N) : shiftCfg b 0 c = c := by
  funext r
  simp only [shiftCfg, sShift_zero]

/-- The configurations of `k + 1` slots with the cell point `0`. -/
abbrev Cfg0 (N b k : ℕ) : Type := {c : Fin (k + 1) → JSlot N // sCellPt b (c 0).1 = 0}

/-- **Configurations as (cell point, configuration of cell point `0`).** -/
def cfgEquiv (hb : 1 ≤ b) (k : ℕ) : Pt ℤ × Cfg0 N b k ≃ (Fin (k + 1) → JSlot N) where
  toFun p := shiftCfg b p.1 p.2.1
  invFun c := (sCellPt b (c 0).1, ⟨shiftCfg b (-sCellPt b (c 0).1) c, by
    simp only [shiftCfg, sCellPt_shift hb, add_neg_cancel]⟩)
  left_inv p := by
    obtain ⟨y, c, hc⟩ := p
    have h1 : sCellPt b ((shiftCfg b y c) 0).1 = y := by
      simp only [shiftCfg, sCellPt_shift hb, hc, zero_add]
    ext1
    · exact h1
    · apply Subtype.ext
      simp only [h1, shiftCfg_add, neg_add_cancel, shiftCfg_zero]
  right_inv c := by
    simp only [shiftCfg_add, add_neg_cancel, shiftCfg_zero]

theorem cfgEquiv_apply (hb : 1 ≤ b) {k : ℕ} (p : Pt ℤ × Cfg0 N b k) :
    cfgEquiv hb k p = shiftCfg b p.1 p.2.1 := rfl

theorem cellPt_shiftCfg (hb : 1 ≤ b) {k : ℕ} (y : Pt ℤ) (c : Cfg0 N b k) :
    sCellPt b ((shiftCfg b y c.1) 0).1 = y := by
  simp only [shiftCfg, sCellPt_shift hb, c.2, zero_add]

/-! ## `cfgDist` -/

theorem cfgDist_nonneg {k : ℕ} (c : Fin (k + 1) → JSlot N) : 0 ≤ cfgDist b c :=
  (Lib.Misc.enorm4_nonneg _).trans (Lib.LatticeSym.cfgDist_ge c 0)

theorem cfgDist_shift (hb : 1 ≤ b) {k : ℕ} (u : Pt ℤ) (c : Fin (k + 1) → JSlot N) :
    cfgDist b (shiftCfg b u c) = cfgDist b c := by
  unfold cfgDist
  congr 1
  funext r
  simp only [shiftCfg, sPos_shift hb, sCellPt_shift hb, Lib.Misc.ptR_add]
  congr 1
  abel

/-- The position of a label of a configuration of cell point `0` is within `cfgDist` of the origin. -/
theorem enorm4_pos_le {k : ℕ} (c : Cfg0 N b k) (r : Fin (k + 1)) :
    enorm4 ((jointSiteSites b).pos (c.1 r).1) ≤ cfgDist b c.1 := by
  have := Lib.LatticeSym.cfgDist_ge (b := b) c.1 r
  rwa [c.2, Lib.Misc.ptR_zero, sub_zero] at this

theorem pos_shiftCfg (hb : 1 ≤ b) {k : ℕ} (y : Pt ℤ) (c : Fin k → JSlot N) (r : Fin k) :
    (jointSiteSites b).pos ((shiftCfg b y c) r).1 = (jointSiteSites b).pos (c r).1 + ptR y :=
  sPos_shift hb y (c r).1

/-! ## The types take finitely many values -/

/-- The candidate types. -/
def typOf (b : ℕ) : (Bool × (Dir → Fin (b + 1)) × Dir) ⊕ (Dir → Fin (b + 1)) → (Bool × Pt ℤ × Dir) ⊕ Pt ℤ :=
  Sum.map (fun p => (p.1, fun k => ((p.2.1 k : ℕ) : ℤ), p.2.2)) fun v k => ((v k : ℕ) : ℤ)

theorem cellOffZ_mem (hb : 1 ≤ b) (x : Pt ℤ) : ∃ v : Dir → Fin (b + 1), cellOffZ b x = fun k => ((v k : ℕ) : ℤ) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  refine ⟨fun k => ⟨(x k % (b : ℤ)).toNat, ?_⟩, ?_⟩
  · have h1 := Int.emod_lt_of_pos (x k) hb'
    have h0 := Int.emod_nonneg (x k) hb'.ne'
    omega
  · funext k
    simp only [cellOffZ]
    have h0 := Int.emod_nonneg (x k) hb'.ne'
    simp [Int.toNat_of_nonneg h0]

theorem sType_finite (hb : 1 ≤ b) : (Set.range (sType b)).Finite := by
  refine (Set.finite_range (typOf b)).subset ?_
  rintro _ ⟨s, rfl⟩
  rcases s with (e | e) | x
  · obtain ⟨v, hv⟩ := cellOffZ_mem hb e.1
    exact ⟨Sum.inl (true, v, e.2), by simp [typOf, sType, jType, hv]⟩
  · exact ⟨Sum.inl (false, fun _ => 0, e.2), by simp [typOf, sType, jType]; rfl⟩
  · obtain ⟨v, hv⟩ := cellOffZ_mem hb x
    exact ⟨Sum.inr v, by simp [typOf, sType, fineType, hv]⟩

end YMFlow.M3.Proofs.TwoVertices
