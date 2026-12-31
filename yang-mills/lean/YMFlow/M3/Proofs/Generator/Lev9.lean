module

public import YMFlow.M3.Proofs.Generator.Lev8
public import YMFlow.M3.Proofs.Generator.Conv

/-!
# l.generator, helper: the limit of the truncated products as kernels
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ}

theorem abs_pct_le (l : ℕ) (x : Dir → ℝ) : |pct l x| ≤ 1 := by
  cases l with
  | zero => show |(0 : ℝ)| ≤ 1; rw [abs_zero]; exact zero_le_one
  | succ l => exact abs_ct_le l x

/-- The affine functions of the displacement. -/
def aff (A : Dir → LieIdx N → LieIdx N → ℝ) (B : Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ) : Fam N Unit Dir :=
  fun _ l α β x => A l α β + B l α β x

/-- The index of the convolutions: the radius, the directions, the colours. -/
abbrev Ix (ι : Type) (N : ℕ) : Type := ι × Dir × Dir × LieIdx N × LieIdx N × LieIdx N

/-- The right factors. -/
def fR {ι : Type} (f : ι → Fam N Dir Dir) (p : Ix ι N) : (Dir → ℝ) → ℝ := f p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

/-- The left factors. -/
def fL {ι : Type} (g : ι → Fam N Unit Dir) (p : Ix ι N) : (Dir → ℝ) → ℝ := g p.1 () p.2.1 p.2.2.2.1 p.2.2.2.2.1

/-- The offsets. -/
def o1 {ι : Type} (p : Ix ι N) : Dir → ℝ := -hf p.2.1

/-- The offsets. -/
def o2 {ι : Type} (p : Ix ι N) : Dir → ℝ := hf p.2.1 - hf p.2.2.1

theorem norm_o1 {ι : Type} (p : Ix ι N) : ‖o1 p‖ ≤ 1 := by rw [o1, norm_neg, norm_hf]; norm_num

theorem norm_o2 {ι : Type} (p : Ix ι N) : ‖o2 p‖ ≤ 1 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_hf, norm_hf]; norm_num

theorem o_add {ι : Type} (p : Ix ι N) : o1 p + o2 p = -hf p.2.2.1 := by unfold o1 o2; abel

theorem disp_eq (x : Pt ℤ) (e : Link ℤ) : lkP.pos x - lkL.pos e = ptR (x - e.1) + -hf e.2 := by
  rw [pos_P, ptR_sub']
  show ptR x - (ptR e.1 + hf e.2) = _
  abel

/-- The product of the truncated kernels is a sum of convolutions. -/
theorem pp_cvt {ι : Type} (f : ι → Fam N Dir Dir) (g : ι → Fam N Unit Dir) (i : ι) (L : ℕ) (x : Pt ℤ) (e : Link ℤ)
    (α β : LieIdx N) : Lib.Resolvent.pp (tP (g i) L) (tL (f i) L) x e α β =
      ∑ k, ∑ γ, cvt (o1 (i, k, e.2, α, γ, β)) (tr (fR f) (i, k, e.2, α, γ, β) L) (tr (fL g) (i, k, e.2, α, γ, β) L)
        (lkP.pos x - lkL.pos e) := by
  have key : ∀ α β, HasSum (fun e' => (tP (g i) L x e' * tL (f i) L e' e) α β)
      (∑ k, ∑ γ, cvt (o1 (i, k, e.2, α, γ, β)) (tr (fR f) (i, k, e.2, α, γ, β) L) (tr (fL g) (i, k, e.2, α, γ, β) L)
        (lkP.pos x - lkL.pos e)) := fun α β => by
    have h1 : ∀ k γ, HasSum (fun e' : Link ℤ => if e'.2 = k then tP (g i) L x e' α γ * tL (f i) L e' e γ β else 0)
        (cvt (o1 (i, k, e.2, α, γ, β)) (tr (fR f) (i, k, e.2, α, γ, β) L) (tr (fL g) (i, k, e.2, α, γ, β) L)
          (lkP.pos x - lkL.pos e)) := fun k γ => by
      have h2 := (cvt_summable (l := L) (norm_o1 (i, k, e.2, α, γ, β)) (tr (fR f) (i, k, e.2, α, γ, β) L)
        (G := tr (fL g) (i, k, e.2, α, γ, β) L) (fun y hy => tr_zero _ _ _ _ hy) (lkP.pos x - lkL.pos e)).hasSum
      have hinj : Function.Injective fun z : Pt ℤ => ((x - z, k) : Link ℤ) := fun z z' h =>
        sub_right_injective (congrArg Prod.fst h)
      refine (hinj.hasSum_iff fun e' he' => if_neg fun h => he' ⟨x - e'.1, ?_⟩).1 ?_
      · exact Prod.ext (sub_sub_cancel _ _) h.symm
      · refine h2.congr_fun fun z => ?_
        show (if k = k then tP (g i) L x (x - z, k) α γ * tL (f i) L (x - z, k) e γ β else 0) = _
        rw [if_pos rfl]
        have e1 : lkP.pos x - lkL.pos (x - z, k) = ptR z + -hf k := by rw [disp_eq, sub_sub_cancel]
        have e2 : lkL.pos (x - z, k) - lkL.pos e = lkP.pos x - lkL.pos e - (ptR z + -hf k) := by rw [← e1]; abel
        show ct L (lkP.pos x - lkL.pos (x - z, k)) * g i () k α γ (lkP.pos x - lkL.pos (x - z, k)) *
          (ct L (lkL.pos (x - z, k) - lkL.pos e) * f i k e.2 γ β (lkL.pos (x - z, k) - lkL.pos e)) = _
        rw [e1, e2]; rfl
    have h3 := hasSum_sum (s := Finset.univ) fun (k : Dir) _ => hasSum_sum (s := Finset.univ) fun (γ : LieIdx N) _ => h1 k γ
    refine h3.congr_fun fun e' => ?_
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have h : HasSum (fun e' => tP (g i) L x e' * tL (f i) L e' e) _ := Pi.hasSum.2 fun α => Pi.hasSum.2 fun β => key α β
  exact congrFun (congrFun h.tsum_eq α) β

/-- **The limit of the truncated products.** -/
theorem conv_ker {ι : Type} {ℓ : ι → ℝ} (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {e₁ e₂ : ℝ} {c : ℕ} {f : ι → Fam N Dir Dir}
    {g : ι → Fam N Unit Dir} (hf : Sym (fun p : Ix ι N => ℓ p.1) e₁ c (fR f)) (hg : Sym (fun p : Ix ι N => ℓ p.1) e₂ c (fL g))
    (he : -4 ≤ e₁) (hG : Cv (fun p : Ix ι N => ℓ p.1) e₂ (c + 1) o1 (fun p x => ct p.2 x * fL g p.1 x))
    (hS : e₁ + e₂ + 4 < 0 ∨ e₁ + e₂ + 4 = 1) : ∃ m : ι → Fam N Unit Dir,
      Sym (fun p : ι × Unit × Dir × LieIdx N × LieIdx N => ℓ p.1) (e₁ + e₂ + 4) (c + 1 + c + 1)
        (fun p => m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
      ∃ (A : ι → ℕ → Dir → LieIdx N → LieIdx N → ℝ) (B : ι → ℕ → Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ),
        (e₁ + e₂ + 4 < 0 → A = 0 ∧ B = 0) ∧
        (∀ i x e α β, Tendsto (fun L => Lib.Resolvent.pp (tP (g i) L) (tL (f i) L) x e α β -
          kk lkP lkL (aff (A i L) (B i L)) x e α β) atTop (𝓝 (kk lkP lkL (m i) x e α β))) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ i x e α β L, |Lib.Resolvent.pp (tP (g i) L) (tL (f i) L) x e α β - kk lkP lkL (aff (A i L) (B i L)) x e α β| ≤
          K * (1 + ‖lkP.pos x - lkL.pos e‖) ^ (e₁ + e₂ + 4) * Lg (ℓ i) (1 + ‖lkP.pos x - lkL.pos e‖) ^ (c + 1 + c + 1) := by
  have hF := hf.cv (fun p => hℓ p.1) he norm_o2 (χ := fun p => pct p.2) fun p x => abs_pct_le _ _
  obtain ⟨m, hm, A, B, hAB, hl, K, hK, hb⟩ := conv_lim (fun p => hℓ p.1) norm_o1 norm_o2 hf hg hF hG hS
  let C := Dir × LieIdx N
  refine ⟨fun i _ l α β x => ∑ q : C, m (i, q.1, l, α, q.2, β) x,
    Sym.sum _ fun q _ => hm.comp fun p : ι × Unit × Dir × LieIdx N × LieIdx N => (p.1, q.1, p.2.2.1, p.2.2.2.1, q.2, p.2.2.2.2),
    fun i L l α β => ∑ q : C, A (i, q.1, l, α, q.2, β) L, fun i L l α β => ∑ q : C, B (i, q.1, l, α, q.2, β) L,
    fun h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hAB h
    subst h1; subst h2
    exact ⟨by funext i L l α β; exact Finset.sum_const_zero, by funext i L l α β; exact Finset.sum_const_zero⟩
  have e0 : ∀ i x (e : Link ℤ) α β L, Lib.Resolvent.pp (tP (g i) L) (tL (f i) L) x e α β -
      kk lkP lkL (aff (fun l α β => ∑ q : C, A (i, q.1, l, α, q.2, β) L) fun l α β => ∑ q : C, B (i, q.1, l, α, q.2, β) L)
        x e α β = ∑ q : C, (cvt (o1 (i, q.1, e.2, α, q.2, β)) (tr (fR f) (i, q.1, e.2, α, q.2, β) L)
          (tr (fL g) (i, q.1, e.2, α, q.2, β) L) (lkP.pos x - lkL.pos e) - (A (i, q.1, e.2, α, q.2, β) L +
            B (i, q.1, e.2, α, q.2, β) L (lkP.pos x - lkL.pos e))) := fun i x e α β L => by
    rw [pp_cvt, ← Fintype.sum_prod_type', Finset.sum_sub_distrib, Finset.sum_add_distrib]
    show _ - (∑ q : C, A (i, q.1, e.2, α, q.2, β) L + (∑ q : C, B (i, q.1, e.2, α, q.2, β) L) (lkP.pos x - lkL.pos e)) = _
    rw [sum_apply]
  have ev : ∀ (i : ι) x (e : Link ℤ) (α β : LieIdx N) (q : C), ptR (x - e.1) + (o1 ((i, q.1, e.2, α, q.2, β) : Ix ι N) +
      o2 ((i, q.1, e.2, α, q.2, β) : Ix ι N)) = lkP.pos x - lkL.pos e := fun i x e α β q => by
    rw [o_add, disp_eq]
  refine ⟨fun i x e α β => ?_, Fintype.card C * K, by positivity, fun i x e α β L => ?_⟩
  · simp only [e0]
    refine tendsto_finsetSum _ fun q _ => ?_
    have := hl (i, q.1, e.2, α, q.2, β) (x - e.1)
    rw [ev] at this
    exact this
  · rw [e0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => K *
      (1 + ‖lkP.pos x - lkL.pos e‖) ^ (e₁ + e₂ + 4) * Lg (ℓ i) (1 + ‖lkP.pos x - lkL.pos e‖) ^ (c + 1 + c + 1))
      fun q _ => ?_).trans (le_of_eq ?_))
    · have := hb (i, q.1, e.2, α, q.2, β) (x - e.1) L
      rw [ev] at this
      exact this
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end YMFlow.M3.Proofs.Generator
