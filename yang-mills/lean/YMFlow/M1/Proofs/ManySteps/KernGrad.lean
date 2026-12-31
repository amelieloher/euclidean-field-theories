module

public import YMFlow.M1.Proofs.ManySteps.Kern
public import YMFlow.Defs.Field
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# `J_{m,j}` maps gradients to gradients (Statement 4.9 (iv), iterated)
-/

@[expose] public section

noncomputable section

open YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

/-- The hypothesis (iv) of Statement 4.9 for the kernels `J_m`. -/
def GradMap (p : BlockParams) : Prop :=
  ∀ (m : ℕ) (φ : Pt ℤ → ℝ), GrowsPolyPt φ →
    (Jseq p m).act (grad φ) = grad fun x => φ fun α => x α / (p.b : ℤ)

theorem growsPolyPt_div {M : Type} [NormedAddCommGroup M] {φ : Pt ℤ → M} (hφ : GrowsPolyPt φ)
    (b : ℕ) : GrowsPolyPt (fun x : Pt ℤ => φ fun α => x α / (b : ℤ)) := by
  obtain ⟨C, q, h⟩ := hφ
  refine ⟨C, q, fun x => (h _).trans ?_⟩
  have hC : 0 ≤ C := by
    have := (norm_nonneg (φ 0)).trans (by simpa using h 0)
    exact this
  gcongr
  have : pdist (fun α => x α / (b : ℤ)) 0 ≤ pdist x 0 := by
    refine pdist_le_of _ _ _ fun j => ?_
    have h1 := Lib.LatticeSym.natAbs_le_pdist x (0 : Pt ℤ) j
    simp only [Pi.zero_apply, sub_zero] at h1 ⊢
    exact (Int.natAbs_ediv_le_natAbs _ _).trans h1
  exact_mod_cast this

/-- The growth bound of a gradient, with the constants. -/
theorem grad_bound {M : Type} [NormedAddCommGroup M] {φ : Pt ℤ → M} {C : ℝ} {q : ℕ}
    (h : ∀ x : Pt ℤ, ‖φ x‖ ≤ C * (1 + (pdist x 0 : ℝ)) ^ q) (e : Link ℤ) :
    ‖grad φ e‖ ≤ 2 * C * 2 ^ q * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  have h1 := h e.1
  have h2 := h e.tgt
  have hd : (pdist e.tgt 0 : ℝ) ≤ (pdist e.1 0 : ℝ) + 1 := by
    have : pdist e.tgt 0 ≤ pdist e.1 0 + 1 := by
      refine pdist_le_of _ _ _ fun j => ?_
      have h1 := Lib.LatticeSym.natAbs_le_pdist e.1 (0 : Pt ℤ) j
      simp only [Pi.zero_apply, sub_zero, Link.tgt, Pi.add_apply] at h1 ⊢
      have : (e.1 j + unit e.2 j).natAbs ≤ (e.1 j).natAbs + 1 := by
        refine (Int.natAbs_add_le _ _).trans ?_
        have : (unit e.2 j : ℤ).natAbs ≤ 1 := by
          unfold unit
          by_cases h : j = e.2
          · subst h; simp
          · simp [h]
        omega
      omega
    exact_mod_cast this
  have hC : 0 ≤ C := (norm_nonneg (φ 0)).trans (by simpa using h 0)
  have hx : 0 ≤ (pdist e.1 0 : ℝ) := Nat.cast_nonneg _
  have hq1 : (1 + (pdist e.tgt 0 : ℝ)) ^ q ≤ (2 * (1 + (pdist e.1 0 : ℝ))) ^ q := by
    gcongr; linarith
  have hq0 : (1 + (pdist e.1 0 : ℝ)) ^ q ≤ (2 * (1 + (pdist e.1 0 : ℝ))) ^ q := by
    gcongr; linarith
  unfold grad
  calc ‖φ e.tgt - φ e.1‖ ≤ ‖φ e.tgt‖ + ‖φ e.1‖ := norm_sub_le _ _
    _ ≤ C * (1 + (pdist e.tgt 0 : ℝ)) ^ q + C * (1 + (pdist e.1 0 : ℝ)) ^ q := add_le_add h2 h1
    _ ≤ C * (2 * (1 + (pdist e.1 0 : ℝ))) ^ q + C * (2 * (1 + (pdist e.1 0 : ℝ))) ^ q := by gcongr
    _ = 2 * C * 2 ^ q * (1 + (pdist e.1 0 : ℝ)) ^ q := by rw [mul_pow]; ring

/-- The gradient of a function of polynomial growth has polynomial growth. -/
theorem growsPoly_grad {M : Type} [NormedAddCommGroup M] {φ : Pt ℤ → M} (hφ : GrowsPolyPt φ) :
    GrowsPoly (grad φ) := by
  obtain ⟨C, q, h⟩ := hφ
  exact ⟨_, q, grad_bound h⟩

theorem growsPolyPt_coord (φ : Pt ℤ → Lie N) (hφ : GrowsPolyPt φ) (a : LieIdx N) :
    GrowsPolyPt (fun x => inner ℝ (lieBasis N a) (φ x)) := by
  obtain ⟨C, q, h⟩ := hφ
  refine ⟨C, q, fun x => ?_⟩
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1 a, one_mul]
  exact h x

/-- One step: `J_m ∇φ = ∇φ̄` for `φ` with values in the Lie algebra. -/
theorem jseq_act_grad {p : BlockParams} (hI : GradMap p) (m : ℕ) {q : ℕ} {R : ℝ}
    (hR : RowQ (Jseq p m) q R) (φ : Pt ℤ → Lie N) (hφ : GrowsPolyPt φ) {CB : ℝ}
    (hq : ∀ e, ‖grad φ e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q) (hC : 0 ≤ CB) :
    (Jseq p m).act (grad φ) = grad fun x => φ fun α => x α / (p.b : ℤ) := by
  funext e
  refine InnerProductSpace.ext_inner_left_basis (lieBasis N).toBasis fun a => ?_
  simp only [OrthonormalBasis.coe_toBasis]
  have hs : Summable fun f => Jseq p m e f • grad φ f :=
    Summable.of_norm (act_bound hR (grad φ) hC hq e).1
  have h1 : inner ℝ (lieBasis N a) ((Jseq p m).act (grad φ) e) =
      ((Jseq p m).act (grad fun x => inner ℝ (lieBasis N a) (φ x)) e) := by
    unfold Kern.act
    have := (innerSL ℝ (lieBasis N a)).map_tsum hs
    simp only [innerSL_apply_apply] at this
    rw [this]
    refine tsum_congr fun f => ?_
    rw [real_inner_smul_right]
    simp [grad, inner_sub_right]
  rw [h1, hI m _ (growsPolyPt_coord φ hφ a)]
  simp [grad, inner_sub_right]

theorem GrowsPoly.const_nonneg {M : Type} [NormedAddCommGroup M] {B : Field ℤ M} {C : ℝ} {q : ℕ}
    (h : ∀ e : Link ℤ, ‖B e‖ ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q) : 0 ≤ C := by
  have := (norm_nonneg (B ⟨0, 0⟩)).trans (h ⟨0, 0⟩)
  simpa [pdist] using this

/-- `J_{m,j} ∇φ = ∇φ'` with `φ'` of polynomial growth. -/
theorem jmulti_act_grad {p : BlockParams} {c C : ℝ} (hb : 1 ≤ p.b) (hc : 0 < c) (hC : 0 < C)
    (hL : JDecay p c C) (hI : GradMap p) (m : ℕ) : ∀ (j : ℕ) (φ : Pt ℤ → Lie N), GrowsPolyPt φ →
      ∃ φ' : Pt ℤ → Lie N, GrowsPolyPt φ' ∧ (Jmulti p m j).act (grad φ) = grad φ'
  | 0, φ, hφ => ⟨φ, hφ, by
      funext e
      simp only [Jmulti, Kern.act, Kern.idK]
      rw [tsum_eq_single e]
      · simp
      · intro f hf; simp [Ne.symm hf]⟩
  | j + 1, φ, hφ => by
    obtain ⟨CB, q, hgq⟩ := growsPoly_grad hφ
    have hCB := GrowsPoly.const_nonneg hgq
    obtain ⟨RA, -, hRA⟩ := jrow hb hc hC hL j q
    obtain ⟨RC, -, hRC⟩ := jrow hb hc hC hL 1 q
    have hRC' : RowQ (Jseq p (m + j)) q RC := by
      rw [← Jmulti_one]; exact fun e => hRC _ e
    have hstep := jseq_act_grad hI (m + j) hRC' φ hφ hgq hCB
    obtain ⟨φ', hφ', hφ'e⟩ := jmulti_act_grad hb hc hC hL hI m j _ (growsPolyPt_div hφ p.b)
    refine ⟨φ', hφ', ?_⟩
    funext e
    have e1 : Jmulti p m (j + 1) = (Jmulti p m j).comp (Jseq p (m + j)) := rfl
    rw [e1, comp_act (fun e => hRA m e) hRC' (grad φ) hCB hgq e, hstep, hφ'e]

end YMFlow.M1.ManySteps
