module

public import YMFlow.M2.Proofs.FormalZ.WFin1
import YMFlow.Lib.Gaussian.Gaussian06

/-!
# x.formalz, helper (`PartWick`): the value at `B` of `S_J H` for `H` supported on finitely many fine links

If `G(s) = Σ_{e' : Fin d → Fi'} Π_i J(φ e'_i, c_i) H'(e', α)` (`substJ_restr`), then
`G[B] = Σ_{e', α} H'(e', α) Π_i ⟨u_{α_i}, (JB)(φ e'_i)⟩`: the sums over the coarse links factor (absolutely convergent
products) and `Σ_c J(e,c)⟨u_a, B_c⟩ = ⟨u_a, (JB)(e)⟩`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The sum over a slot with a fixed component of the basis. -/
theorem tsum_slice (g : Link ℤ → ℝ) (a : LieIdx N) :
    ((Summable fun c => ‖g c‖) →
      Summable fun p : Link ℤ × LieIdx N => ‖if p.2 = a then g p.1 else 0‖) ∧
    ∑' p : Link ℤ × LieIdx N, (if p.2 = a then g p.1 else 0) = ∑' c, g c := by
  have hk : Injective fun c : Link ℤ => (c, a) := fun c c' h => (Prod.mk.inj h).1
  have hs : ∀ p : Link ℤ × LieIdx N, p ∉ Set.range (fun c : Link ℤ => (c, a)) → p.2 ≠ a := by
    intro p hp h
    exact hp ⟨p.1, by rw [← h]⟩
  refine ⟨fun h => ?_, ?_⟩
  · refine (hk.summable_iff (f := fun p : Link ℤ × LieIdx N => ‖if p.2 = a then g p.1 else 0‖)
      fun p hp => by simp [hs p hp]).1 (h.congr fun c => ?_)
    simp
  · rw [← hk.tsum_eq]
    · simp
    · intro p hp
      by_contra hc
      exact hp (by simp [hs p hc])

theorem inner_act (J : Kern) (B : Field ℤ (Lie N)) (e : Link ℤ) (h : Summable fun f => |J e f| * ‖B f‖)
    (a : LieIdx N) : ∑' c, J e c * inner ℝ (lieBasis N a) (B c) = inner ℝ (lieBasis N a) (J.act B e) := by
  have := (innerSL ℝ (lieBasis N a)).map_tsum (act_summable h)
  simp only [innerSL_apply_apply, inner_smul_right] at this
  exact this.symm

theorem summable_jb (J : Kern) (B : Field ℤ (Lie N)) (e : Link ℤ) (h : Summable fun f => |J e f| * ‖B f‖)
    (a : LieIdx N) : Summable fun c => ‖J e c * inner ℝ (lieBasis N a) (B c)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_) h
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [OrthonormalBasis.norm_eq_one, one_mul]

variable {Fi' : Type} [Fintype Fi']

/-- The slot factors of the value at `B`. -/
def psiS (φ : Fi' → Link ℤ) (J : Kern) (B : Field ℤ (Lie N)) {D : ℕ} (e' : Fin D → Fi') (α : Fin D → LieIdx N)
    (i : Fin D) (p : Link ℤ × LieIdx N) : ℝ :=
  if p.2 = α i then J (φ (e' i)) p.1 * inner ℝ (lieBasis N (α i)) (B p.1) else 0

theorem expand_pt (φ : Fi' → Link ℤ) (J : Kern) (B : Field ℤ (Lie N)) {D : ℕ}
    (h : (Fin D → MSlot Fi' Empty N) → ℝ) (s : Fin D → Link ℤ × LieIdx N) :
    (∑ e' : Fin D → Fi', (∏ i, J (φ (e' i)) (s i).1) * h (fun i => (Sum.inl (e' i), (s i).2))) *
        ∏ i, inner ℝ (lieBasis N (s i).2) (B (s i).1) =
      ∑ e' : Fin D → Fi', ∑ α : Fin D → LieIdx N,
        h (fun i => (Sum.inl (e' i), α i)) * ∏ i, psiS φ J B e' α i (s i) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have hp : ∀ α : Fin D → LieIdx N, (∏ i, psiS φ J B e' α i (s i)) = if α = (fun i => (s i).2) then
      (∏ i, J (φ (e' i)) (s i).1) * ∏ i, inner ℝ (lieBasis N (s i).2) (B (s i).1) else 0 := by
    intro α
    split_ifs with hα
    · subst hα
      simp [psiS, Finset.prod_mul_distrib]
    · obtain ⟨i, hi⟩ : ∃ i, (s i).2 ≠ α i := by
        by_contra hc
        push Not at hc
        exact hα (funext fun i => (hc i).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [psiS, hi])
  simp only [hp, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

omit [Fintype Fi'] in
theorem slot_sum (φ : Fi' → Link ℤ) (J : Kern) (B : Field ℤ (Lie N))
    (hJB : ∀ x, Summable fun c => |J (φ x) c| * ‖B c‖) {D : ℕ} (e' : Fin D → Fi') (α : Fin D → LieIdx N)
    (i : Fin D) : (Summable fun p => ‖psiS φ J B e' α i p‖) ∧
      ∑' p, psiS φ J B e' α i p = inner ℝ (lieBasis N (α i)) (J.act B (φ (e' i))) := by
  have h := tsum_slice (N := N) (fun c => J (φ (e' i)) c * inner ℝ (lieBasis N (α i)) (B c)) (α i)
  exact ⟨h.1 (summable_jb J B _ (hJB _) _), h.2.trans (inner_act J B _ (hJB _) _)⟩

/-- **The value at `B` of one degree.** -/
theorem eval_deg (φ : Fi' → Link ℤ) (J : Kern) (B : Field ℤ (Lie N))
    (hJB : ∀ x, Summable fun c => |J (φ x) c| * ‖B c‖) {D : ℕ} (h : (Fin D → MSlot Fi' Empty N) → ℝ) :
    ∑' s : Fin D → Link ℤ × LieIdx N,
        (∑ e' : Fin D → Fi', (∏ i, J (φ (e' i)) (s i).1) * h (fun i => (Sum.inl (e' i), (s i).2))) *
          ∏ i, inner ℝ (lieBasis N (s i).2) (B (s i).1) =
      ∑ e' : Fin D → Fi', ∑ α : Fin D → LieIdx N,
        h (fun i => (Sum.inl (e' i), α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (J.act B (φ (e' i))) := by
  simp only [expand_pt]
  have hs : ∀ (e' : Fin D → Fi') (α : Fin D → LieIdx N),
      Summable fun s : Fin D → Link ℤ × LieIdx N => h (fun i => (Sum.inl (e' i), α i)) *
        ∏ i, psiS φ J B e' α i (s i) := fun e' α =>
    ((Lib.Gaussian.tsum_pi_prod_real D _ fun i => (slot_sum φ J B hJB e' α i).1).1.of_norm).mul_left _
  rw [Summable.tsum_finsetSum fun e' _ => summable_sum fun α _ => hs e' α]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Summable.tsum_finsetSum fun α _ => hs e' α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [tsum_mul_left, (Lib.Gaussian.tsum_pi_prod_real D _ fun i => (slot_sum φ J B hJB e' α i).1).2]
  simp only [fun i => (slot_sum φ J B hJB e' α i).2]

/-- The tuples of slots of `Fi'` as pairs of tuples of links and of basis indices. -/
def slotEquiv (Fi' : Type) (N D : ℕ) : (Fin D → Fi') × (Fin D → LieIdx N) ≃ (Fin D → MSlot Fi' Empty N) where
  toFun p i := (Sum.inl (p.1 i), p.2 i)
  invFun s := (fun i => (s i).1.elim id fun e => e.elim, fun i => (s i).2)
  left_inv p := by simp
  right_inv s := by
    funext i
    rcases h : s i with ⟨u | e, a⟩
    · simp [h]
    · exact e.elim

theorem kernEvalT_eq_sum {D : ℕ} (h : (Fin D → MSlot Fi' Empty N) → ℝ) (X : Fi' ⊕ Empty → Lie N) :
    M2.kernEvalT h X = ∑ e' : Fin D → Fi', ∑ α : Fin D → LieIdx N,
      h (fun i => (Sum.inl (e' i), α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (X (Sum.inl (e' i))) := by
  unfold M2.kernEvalT
  rw [← (slotEquiv Fi' N D).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **`G[B]` is the finite value `Σ_d H'_d[X]` at `X = (JB)∘φ`.** -/
theorem eval_subst (φ : Fi' → Link ℤ) (J : Kern) (B : Field ℤ (Lie N))
    (hJB : ∀ x, Summable fun c => |J (φ x) c| * ‖B c‖) (G : ZPoly N) (H' : MFam Fi' Empty N) {Dm : ℕ}
    (hH : ∀ D, Dm < D → H' D = 0)
    (hG : ∀ D s, G D s = ∑ e' : Fin D → Fi', (∏ i, J (φ (e' i)) (s i).1) *
      H' D (fun i => (Sum.inl (e' i), (s i).2))) :
    ZPoly.eval G B = M2.polyEvalT H' Dm (Sum.elim (fun x => J.act B (φ x)) Empty.elim) := by
  have hD : ∀ D, ∑' s : Fin D → Link ℤ × LieIdx N, G D s * ∏ i, inner ℝ (lieBasis N (s i).2) (B (s i).1) =
      M2.kernEvalT (H' D) (Sum.elim (fun x => J.act B (φ x)) Empty.elim) := by
    intro D
    simp only [hG]
    rw [eval_deg φ J B hJB, kernEvalT_eq_sum]
    rfl
  unfold ZPoly.eval M2.polyEvalT
  simp only [hD]
  refine tsum_eq_sum fun D hD' => ?_
  rw [Finset.mem_range, not_lt] at hD'
  rw [hH D (by omega)]
  simp [M2.kernEvalT]

end YMFlow.M2.Proofs.FormalZ
