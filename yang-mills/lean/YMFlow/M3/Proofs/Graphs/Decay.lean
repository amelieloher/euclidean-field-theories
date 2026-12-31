module

public import YMFlow.M3.Proofs.Graphs.KD

/-!
# x.graphs, stage 4j: exponential decay of the pair

`ExD`: entries at most `C (1 + |p|)^k exp(-κ|p - q|)`. The class is closed under sums, products and transposes and contains the
matrices of which `𝒢` and `𝒩` are made (`exd_mG`, `exd_mN`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

/-! ## The class -/

/-- Exponential decay with a constant which grows polynomially in the position of the row. -/
def ExD {α β : Type} (p : α → Dir → ℝ) (q : β → Dir → ℝ) (A : α → β → T3) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ a b,
    n3 (A a b) ≤ C * (1 + enorm4 (p a)) ^ k * Real.exp (-(κ * enorm4 (p a - q b)))

section Cls

variable {α β γ : Type} {p : α → Dir → ℝ} {q : β → Dir → ℝ} {r : γ → Dir → ℝ}

theorem ExD.add {A B : α → β → T3} (hA : ExD p q A) (hB : ExD p q B) : ExD p q fun a b => A a b + B a b := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := hA
  obtain ⟨κ', hκ', C', hC', k', h'⟩ := hB
  refine ⟨min κ κ', lt_min hκ hκ', C + C', by positivity, k + k', fun a b => ?_⟩
  have hd := Lib.Misc.enorm4_nonneg (p a - q b)
  have hw : 1 ≤ 1 + enorm4 (p a) := by linarith [Lib.Misc.enorm4_nonneg (p a)]
  have m : ∀ {D μ : ℝ} {j : ℕ}, 0 ≤ D → min κ κ' ≤ μ → j ≤ k + k' →
      D * (1 + enorm4 (p a)) ^ j * Real.exp (-(μ * enorm4 (p a - q b))) ≤
        D * (1 + enorm4 (p a)) ^ (k + k') * Real.exp (-(min κ κ' * enorm4 (p a - q b))) := fun {D μ j} hD hμ hj => by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hj) hD) (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hμ hd))) (Real.exp_pos _).le (by positivity)
  calc n3 (A a b + B a b) ≤ n3 (A a b) + n3 (B a b) := n3_add_le _ _
    _ ≤ _ := add_le_add ((h a b).trans (m hC (min_le_left _ _) (Nat.le_add_right _ _)))
        ((h' a b).trans (m hC' (min_le_right _ _) (Nat.le_add_left _ _)))
    _ = _ := by ring

theorem ExD.neg {A : α → β → T3} (hA : ExD p q A) : ExD p q fun a b => -A a b := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := hA
  exact ⟨κ, hκ, C, hC, k, fun a b => by rw [n3_neg]; exact h a b⟩

theorem ExD.sub {A B : α → β → T3} (hA : ExD p q A) (hB : ExD p q B) : ExD p q fun a b => A a b - B a b := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

theorem ExD.of_le {A B : α → β → T3} (hB : ExD p q B) (h : ∀ a b, n3 (A a b) ≤ n3 (B a b)) : ExD p q A := by
  obtain ⟨κ, hκ, C, hC, k, h'⟩ := hB
  exact ⟨κ, hκ, C, hC, k, fun a b => (h a b).trans (h' a b)⟩

theorem ExD.tp {A : α → β → T3} (hA : ExD p q A) : ExD q p (tp A) := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := hA
  obtain ⟨B, hB, h1⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hκ) k
  refine ⟨κ / 2, half_pos hκ, C * B, by positivity, k, fun b a => ?_⟩
  have e1 : enorm4 (q b - p a) = enorm4 (p a - q b) := by rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]
  have h2 := w_le_dd (q b) (p a)
  unfold dd at h2
  rw [e1] at h2 ⊢
  set d := enorm4 (p a - q b)
  have hd : 0 ≤ d := Lib.Misc.enorm4_nonneg _
  have hb := Lib.Misc.enorm4_nonneg (q b)
  have ha := Lib.Misc.enorm4_nonneg (p a)
  calc n3 (A a b) ≤ C * (1 + enorm4 (p a)) ^ k * Real.exp (-(κ * d)) := h a b
    _ ≤ C * ((1 + enorm4 (q b)) ^ k * (B * Real.exp (κ / 2 * d))) * Real.exp (-(κ * d)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (Real.exp_pos _).le
        refine (pow_le_pow_left₀ (by positivity) h2 k).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (h1 d hd) (by positivity)
    _ = C * B * (1 + enorm4 (q b)) ^ k * (Real.exp (κ / 2 * d) * Real.exp (-(κ * d))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- **The products.** -/
theorem ExD.mm {A : α → β → T3} {B : β → γ → T3} (hw : IsWt fun b => 1 + enorm4 (q b)) (hA : ExD p q A) (hB : ExD q r B) :
    ExD p r (mm A B) := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := hA
  obtain ⟨κ', hκ', C', hC', k', h'⟩ := hB
  set c := min κ κ' with hc
  have hc0 : 0 < c := lt_min hκ hκ'
  obtain ⟨M, hM, h1⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc0) (k' + 6)
  set Z := ∑' b, ((1 + enorm4 (q b)) ^ 6)⁻¹ with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun b => by have := Lib.Misc.enorm4_nonneg (q b); positivity
  have key : ∀ a g b, n3 (A a b) * n3 (B b g) ≤
      C * C' * M * (1 + enorm4 (p a)) ^ (k + k' + 6) * Real.exp (-(c / 2 * enorm4 (p a - r g))) * ((1 + enorm4 (q b)) ^ 6)⁻¹ :=
    fun a g b => by
      have ha := Lib.Misc.enorm4_nonneg (p a)
      have hb := Lib.Misc.enorm4_nonneg (q b)
      set x := enorm4 (p a - q b) with hx
      set y := enorm4 (q b - r g) with hy
      have hx0 : 0 ≤ x := Lib.Misc.enorm4_nonneg _
      have hy0 : 0 ≤ y := Lib.Misc.enorm4_nonneg _
      have h2 : 1 + enorm4 (q b) ≤ (1 + enorm4 (p a)) * (1 + x) := w_le_dd _ _
      have h3 : enorm4 (p a - r g) ≤ x + y := by
        have := YMFlow.Lib.Taylor.enorm4_add_le (p a - q b) (q b - r g)
        rwa [sub_add_sub_cancel] at this
      have h4 : (1 + enorm4 (q b)) ^ (k' + 6) ≤ (1 + enorm4 (p a)) ^ (k' + 6) * (M * Real.exp (c / 2 * x)) := by
        refine (pow_le_pow_left₀ (by positivity) h2 _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (h1 x hx0) (by positivity)
      have h5 : 0 < (1 + enorm4 (q b)) ^ 6 := by positivity
      have e1 : Real.exp (-(κ * x)) * Real.exp (-(κ' * y)) * Real.exp (c / 2 * x) ≤ Real.exp (-(c / 2 * enorm4 (p a - r g))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have a1 : c * x ≤ κ * x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx0
        have a2 : c * y ≤ κ' * y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy0
        have a3 := mul_le_mul_of_nonneg_left h3 (half_pos hc0).le
        nlinarith [mul_nonneg hc0.le hy0]
      rw [← div_eq_mul_inv, le_div_iff₀ h5]
      calc n3 (A a b) * n3 (B b g) * (1 + enorm4 (q b)) ^ 6
          ≤ (C * (1 + enorm4 (p a)) ^ k * Real.exp (-(κ * x))) * (C' * (1 + enorm4 (q b)) ^ k' * Real.exp (-(κ' * y))) *
            (1 + enorm4 (q b)) ^ 6 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (h a b) (h' b g) (n3_nonneg _) (by positivity)) h5.le
        _ = C * C' * (1 + enorm4 (p a)) ^ k * (Real.exp (-(κ * x)) * Real.exp (-(κ' * y))) * (1 + enorm4 (q b)) ^ (k' + 6) := by
            rw [pow_add]; ring
        _ ≤ C * C' * (1 + enorm4 (p a)) ^ k * (Real.exp (-(κ * x)) * Real.exp (-(κ' * y))) *
            ((1 + enorm4 (p a)) ^ (k' + 6) * (M * Real.exp (c / 2 * x))) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = C * C' * M * (1 + enorm4 (p a)) ^ (k + k' + 6) *
            (Real.exp (-(κ * x)) * Real.exp (-(κ' * y)) * Real.exp (c / 2 * x)) := by
            rw [add_assoc k, pow_add _ k]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)
  refine ⟨c / 2, half_pos hc0, C * C' * M * Z, by positivity, k + k' + 6, fun a g => ?_⟩
  have hs := hw.summ.mul_left (C * C' * M * (1 + enorm4 (p a)) ^ (k + k' + 6) * Real.exp (-(c / 2 * enorm4 (p a - r g))))
  have hsm : Sm fun b => A a b * B b g := Sm.of_le hs fun b => (n3_mul_le _ _).trans (key a g b)
  show n3 (∑' b, A a b * B b g) ≤ _
  refine (n3_tsum_le hsm).trans ((hsm.tsum_le_tsum (fun b => (n3_mul_le _ _).trans (key a g b)) hs).trans ?_)
  rw [tsum_mul_left]
  exact le_of_eq (by ring)

end Cls

/-! ## The matrices -/

variable {N : ℕ}

/-- The positions of the labels. -/
def pF (i : (Fw N).ι) : Dir → ℝ := linkSites.pos (show FLab N from i).1
/-- The positions of the gauge labels. -/
def pG (φ : (Gw N).ι) : Dir → ℝ := ptSites.pos (show GLab N from φ).1

theorem exd_one {α : Type} (p : α → Dir → ℝ) {A : α → α → T3} (h : ∀ a b, n3 (A a b) ≤ n3 (I3 a b : T3)) : ExD p p A := by
  refine ⟨1, one_pos, n3 1, n3_nonneg _, 0, fun a b => (h a b).trans ?_⟩
  by_cases e : a = b
  · subst e
    rw [I3, if_pos rfl, sub_self, YMFlow.Lib.Misc.enorm4_zero, mul_zero, neg_zero, Real.exp_zero, pow_zero, mul_one, mul_one]
  · rw [I3, if_neg e, n3_zero]
    have := n3_nonneg 1
    positivity

theorem pr_le (A : WTy) (p : A.ι → Prop) (a b : A.ι) : n3 ((pr A p).m a b) ≤ n3 (I3 a b : T3) := by
  rw [pr_m, I3]
  by_cases h1 : a = b
  · by_cases h2 : p a
    · rw [if_pos ⟨h1, h2⟩, if_pos h1]
    · rw [if_neg fun h => h2 h.2, n3_zero]; exact n3_nonneg _
  · rw [if_neg fun h => h1 h.1, if_neg h1]

/-- The decay from the decay in the distance of the points. -/
theorem exd_of_pd {α β : Type} {p : α → Dir → ℝ} {q : β → Dir → ℝ} (x : α → Pt ℤ) (y : β → Pt ℤ)
    (hx : ∀ s, enorm4 (p s - ptR (x s)) ≤ 1) (hy : ∀ s, enorm4 (q s - ptR (y s)) ≤ 1)
    {A : α → β → T3} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ a b, n3 (A a b) ≤ C * Real.exp (-(c * (pdist (x a) (y b) : ℝ)))) : ExD p q A := by
  refine ⟨c / 4, div_pos hc (by norm_num), C * Real.exp c, mul_nonneg hC (Real.exp_pos _).le, 0, fun a b => (h a b).trans ?_⟩
  rw [pow_zero, mul_one, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have e : p a - q b = (p a - ptR (x a)) + ((ptR (x a) - ptR (y b)) + -(q b - ptR (y b))) := by abel
  have a1 := YMFlow.Lib.Taylor.enorm4_add_le (p a - ptR (x a)) ((ptR (x a) - ptR (y b)) + -(q b - ptR (y b)))
  have a2 := YMFlow.Lib.Taylor.enorm4_add_le (ptR (x a) - ptR (y b)) (-(q b - ptR (y b)))
  rw [YMFlow.Lib.Taylor.enorm4_neg] at a2
  rw [← e] at a1
  have a3 := enorm4_ptR_sub (x a) (y b)
  have a4 : enorm4 (p a - q b) ≤ 2 + 4 * (pdist (x a) (y b) : ℝ) := by linarith [hx a, hy b]
  have a5 := mul_le_mul_of_nonneg_left a4 hc.le
  linarith

/-- The same for kernels, on plain labels. -/
theorem exd_of_pd' {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} (x : S → Pt ℤ) (x' : S' → Pt ℤ)
    (hx : ∀ s, enorm4 (dS.pos s - ptR (x s)) ≤ 1) (hx' : ∀ s, enorm4 (dS'.pos s - ptR (x' s)) ≤ 1)
    (A : S × LieIdx N → S' × LieIdx N → T3) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ (p : S × LieIdx N) (q : S' × LieIdx N), n3 (A p q) ≤ C * Real.exp (-(c * (pdist (x p.1) (x' q.1) : ℝ)))) :
    ExD (fun p : S × LieIdx N => dS.pos p.1) (fun q : S' × LieIdx N => dS'.pos q.1) A :=
  exd_of_pd (α := S × LieIdx N) (β := S' × LieIdx N) (p := fun p => dS.pos p.1) (q := fun q => dS'.pos q.1) (fun p => x p.1)
    (fun q => x' q.1) (fun p => hx p.1) (fun q => hx' q.1) (A := A) (C := C) (c := c) hC hc h

theorem wtF : IsWt fun i : (Fw N).ι => 1 + enorm4 (pF i) := isWt_link
theorem wtG : IsWt fun φ : (Gw N).ι => 1 + enorm4 (pG φ) := isWt_pt

theorem exd_comp {A B C : WTy} {p : A.ι → Dir → ℝ} {q : B.ι → Dir → ℝ} {r : C.ι → Dir → ℝ} (hw : IsWt fun b => 1 + enorm4 (q b))
    {f : A ⟶ B} {g : B ⟶ C} (hf : ExD p q f.m) (hg : ExD q r g.m) : ExD p r (f ≫ g).m := hf.mm hw hg

theorem exd_sub {A B : WTy} {p : A.ι → Dir → ℝ} {q : B.ι → Dir → ℝ} {f g : A ⟶ B} (hf : ExD p q f.m) (hg : ExD p q g.m) :
    ExD p q (f - g).m := by rw [sub_m]; exact hf.sub hg

theorem exd_id {A : WTy} (p : A.ι → Dir → ℝ) : ExD p p (𝟙 A : A ⟶ A).m := exd_one p fun _ _ => le_rfl

theorem exd_rinv {A B : WTy} {pA : A.ι → Dir → ℝ} {pB : B.ι → Dir → ℝ} (wA : IsWt fun a => 1 + enorm4 (pA a))
    (wB : IsWt fun b => 1 + enorm4 (pB b)) {p : A ⟶ B} {Q : B ⟶ A} {e : A ⟶ A} (hp : ExD pA pB p.m) (hQ : ExD pB pA Q.m)
    (he : ExD pA pA e.m) : ExD pB pA (rinv p Q e).m := by
  have hE : ExD pA pA (defE p Q e).m := exd_sub he (exd_comp wB hp hQ)
  exact exd_comp wA hQ (((exd_id pA).add hE).add (exd_comp wA hE hE))

/-- Products through the field labels. -/
theorem exd_cF {A C : WTy} {p : A.ι → Dir → ℝ} {r : C.ι → Dir → ℝ} {f : A ⟶ Fw N} {g : Fw N ⟶ C} (hf : ExD p pF f.m)
    (hg : ExD pF r g.m) : ExD p r (f ≫ g).m := exd_comp wtF hf hg

/-- Products through the gauge labels. -/
theorem exd_cG {A C : WTy} {p : A.ι → Dir → ℝ} {r : C.ι → Dir → ℝ} {f : A ⟶ Gw N} {g : Gw N ⟶ C} (hf : ExD p pG f.m)
    (hg : ExD pG r g.m) : ExD p r (f ≫ g).m := exd_comp wtG hf hg

theorem exd_tr {A B : WTy} {p : A.ι → Dir → ℝ} {q : B.ι → Dir → ℝ} {f : A ⟶ B} (hf : ExD p q f.m) : ExD q p (tr' f).m := hf.tp

section Mats

variable (b : ℕ) (X : Lie N)

/-- `𝒟` has finite range. -/
theorem exd_mD : ExD pF pG (mD b X).m := by
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat (fineX b X))
  refine ⟨1, one_pos, 3 * YMFlow.Lib.Taylor.cA (adMat (fineX b X)) * 4 * Real.exp 1, by positivity, 2, fun i φ => ?_⟩
  obtain ⟨e, α⟩ := i
  obtain ⟨x, β⟩ := φ
  have hp := Lib.Misc.enorm4_nonneg (linkSites.pos e)
  by_cases h : ¬ InCoarseZ b x ∧ (e.1 = x ∨ e.tgt = x)
  · have e1 : (mD b X).m (e, α) (x, β) = T3.mk fun n => Dker0 (fineX b X) n e x α β := T3.ext fun n => by
      show (fineD b X) n e x α β = _
      rw [fineD, if_neg h.1]; rfl
    have hd : enorm4 (linkSites.pos e - ptSites.pos x) ≤ 1 := by
      rcases h.2 with h | h
      · rw [← h]; exact link_near e
      · rw [← h, ← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]
        show enorm4 (ptR e.tgt - midpt e) ≤ 1
        rw [tgt_sub_midpt]; exact enorm4_half e.2
    rw [e1]
    refine (n3_D_le (fineX b X) e x α β).trans ?_
    show _ ≤ 3 * YMFlow.Lib.Taylor.cA (adMat (fineX b X)) * 4 * Real.exp 1 * (1 + enorm4 (linkSites.pos e)) ^ 2 *
      Real.exp (-(1 * enorm4 (linkSites.pos e - ptSites.pos x)))
    have h3 : 1 ≤ Real.exp 1 * Real.exp (-(1 * enorm4 (linkSites.pos e - ptSites.pos x))) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc _ ≤ 3 * YMFlow.Lib.Taylor.cA (adMat (fineX b X)) * 4 * wS linkSites (e, α) ^ 2 *
          (Real.exp 1 * Real.exp (-(1 * enorm4 (linkSites.pos e - ptSites.pos x)))) := le_mul_of_one_le_right (by positivity) h3
      _ = _ := by unfold wS; ring
  · have e1 : (mD b X).m (e, α) (x, β) = 0 := T3.ext fun n => by
      show (fineD b X) n e x α β = 0
      rw [fineD]
      split_ifs with hx
      · rfl
      · have h' : ¬ (e.1 = x ∨ e.tgt = x) := fun q => h ⟨hx, q⟩
        push Not at h'
        rw [YMFlow.Lib.SUChart.Dker0_eq_zero (fineX b X) n e h'.1 h'.2]; rfl
    rw [e1, n3_zero]
    show 0 ≤ _ * (1 + enorm4 (linkSites.pos e)) ^ 2 * _
    positivity

variable {b} (hb : 0 < b) [Nontrivial (CV N)]

theorem exd_mS0 : ExD pG pG (mS0 (N := N) hb).m := by
  obtain ⟨C, c, hC, hc, h⟩ := invO_decay (N := N) hb
  have h1 : ∀ φ τ : GLab N, n3 ((mS0 (N := N) hb).m φ τ) ≤ 3 * C * Real.exp (-(c * (pdist φ.1 τ.1 : ℝ))) := fun φ τ =>
    (n3_ite_le (mul_nonneg hC (Real.exp_nonneg _)) (h φ τ)).trans (mul_assoc _ _ _).ge
  have h2 := exd_of_pd' (N := N) (dS := ptSites) (dS' := ptSites) (fun x => x) (fun x => x) pt_near pt_near
    (mS0 (N := N) hb).m (by positivity : 0 ≤ 3 * C) hc h1
  exact h2

omit [Nontrivial (CV N)] in
theorem exd_mJ (b : ℕ) : ExD pG pG (mJ N b).m := by unfold mJ; exact exd_one pG (pr_le _ _)

theorem exd_mS : ExD pG pG (mS hb X).m := by
  have h1 : ExD pG pG (tr' (mD b X) ≫ mD b X).m := exd_cF (exd_tr (exd_mD b X)) (exd_mD b X)
  unfold mS
  exact exd_rinv wtG wtG h1 (exd_mS0 hb) (exd_mJ b)

end Mats

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

theorem exd_mK : ExD pF pF (mK K W0 X).m := by
  obtain ⟨κ, hκ, C, hC, k, h⟩ := fine_dec K W0 X 1
  refine ⟨κ, hκ, C, hC, k, fun i j => ?_⟩
  have h1 := h ![i, j] 0 1
  have e : enorm4 (pF i - pF j) = enorm4 (midpt j.1 - midpt i.1) := by
    rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]; rfl
  rw [e]
  exact h1

variable [Nontrivial (CV N)]

/-- **The decay of `𝒩`.** -/
theorem exd_mN : ExD pG pF (mN K X).m := by
  unfold mN; exact exd_cG (exd_mS X _) (exd_tr (exd_mD K.b X))

theorem exd_mP : ExD pF pF (mP K X).m := by
  have h := exd_cG (exd_mD K.b X) (exd_mN K X)
  unfold mN at h
  unfold mP
  exact exd_sub (exd_id pF) h

variable {K W0 X} {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

omit [Nontrivial (CV N)] in
theorem exd_mG0 (h : IsTreeInv0 K W0 X G0) : ExD pF pF (mG0 h).m := by
  obtain ⟨C, κ, hC, hκ, hd⟩ := eG0_decay h
  have h1 : ∀ p q : FLab N, n3 ((mG0 h).m p q) ≤ 3 * C * Real.exp (-(κ * (pdist p.1.1 q.1.1 : ℝ))) := fun p q =>
    (n3_smul_one _).trans (by have := hd p q; linarith)
  have h2 := exd_of_pd' (N := N) (dS := linkSites) (dS' := linkSites) (fun e => e.1) (fun e => e.1) link_near link_near
    (mG0 h).m (by positivity : 0 ≤ 3 * C) hκ h1
  exact h2

/-- **The decay of `𝒢`.** -/
theorem exd_mG (h : IsTreeInv0 K W0 X G0) : ExD pF pF (mG h).m := by
  have h0 : ExD pF pF (mG0 h).m := exd_mG0 h
  have hf : ExD pF pF (mf N K.b).m := by unfold mf; exact exd_one pF (pr_le _ _)
  have hk : ExD pF pF (mKf K W0 X).m := by unfold mKf; exact exd_cF hf (exd_cF (exd_mK K W0 X) hf)
  have hT : ExD pF pF (mGT h).m := by unfold mGT; exact exd_rinv wtF wtF hk h0 hf
  unfold mG
  exact exd_cF (exd_mP K X) (exd_cF hT (exd_mP K X))

end YMFlow.M3.Proofs.Graphs
