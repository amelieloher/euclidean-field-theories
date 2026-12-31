module

public import YMFlow.M3.Proofs.Generator.Lev3

/-!
# l.generator, helper: the products of the tails with `𝒟` and `𝒦` at `t = 0`
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ} {S S' T T' : Type}

/-- The links as labels. -/
def lkL : Lbl (Link ℤ) Dir where
  eq := Equiv.refl _
  off i := (1 / 2 : ℝ) • (Pi.single i 1 : Dir → ℝ)
  off_le i := by
    rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- The points as labels. -/
def lkP : Lbl (Pt ℤ) Unit where
  eq := (Equiv.prodPUnit _).symm
  off _ := 0
  off_le _ := by rw [norm_zero]; norm_num

theorem pos_L (e : Link ℤ) : lkL.pos e = midpt e := rfl

theorem pos_P (x : Pt ℤ) : lkP.pos x = ptR x := add_zero _

/-- `𝒟` at `t = 0`. -/
def DD0 (N : ℕ) : Link ℤ → Pt ℤ → LieEnd N :=
  fun e x => (if e.tgt = x then 1 else 0) - if e.1 = x then 1 else 0

theorem DD0_mul (F : Pt ℤ → S → LieEnd N) (e : Link ℤ) (s : S) : Lib.Resolvent.pp (DD0 N) F e s = F e.tgt s - F e.1 s := by
  unfold Lib.Resolvent.pp DD0
  have h1 : ∀ y : Pt ℤ, HasSum (fun x => (if y = x then (1 : LieEnd N) else 0) * F x s) (F y s) := fun y => by
    convert hasSum_ite_eq y (F y s) using 1
    funext x
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
  have := (h1 e.tgt).sub (h1 e.1)
  simp only [← sub_mul] at this
  exact this.tsum_eq

theorem mul_DD0 (F : S → Link ℤ → LieEnd N) (s : S) (y : Pt ℤ) :
    Lib.Resolvent.pp F (DD0 N) s y = ∑ l, (F s (y - unit l, l) - F s (y, l)) := by
  unfold Lib.Resolvent.pp DD0
  have h1 : ∀ (z : Pt ℤ) (l : Dir), HasSum (fun e : Link ℤ => if e = (z, l) then F s (z, l) else 0) (F s (z, l)) :=
    fun z l => hasSum_ite_eq (z, l) (F s (z, l))
  have h2 := hasSum_sum (s := Finset.univ) fun (l : Dir) _ => (h1 (y - unit l) l).sub (h1 y l)
  rw [← h2.tsum_eq]
  refine tsum_congr fun e => ?_
  obtain ⟨z, k⟩ := e
  rw [Finset.sum_eq_single k (fun l _ hl => by
    rw [if_neg fun h => hl (congrArg Prod.snd h).symm, if_neg fun h => hl (congrArg Prod.snd h).symm, sub_zero])
    fun h => absurd (Finset.mem_univ k) h, mul_sub]
  congr 1
  · by_cases h : z + unit k = y
    · have h' : z = y - unit k := eq_sub_of_add_eq h
      rw [if_pos (show Link.tgt (z, k) = y from h), if_pos (by rw [h']), mul_one, h']
    · rw [if_neg (show ¬ Link.tgt (z, k) = y from h), if_neg fun h' => h (by
        have h2 : z = y - unit k := (Prod.ext_iff.1 h').1
        rw [h2]; exact sub_add_cancel _ _), mul_zero]
  · by_cases h : z = y
    · subst h; simp
    · rw [if_neg h, if_neg fun h' => h (Prod.ext_iff.1 h').1, mul_zero]

theorem ptR_unit (k : Dir) : ptR (unit k) = (Pi.single k 1 : Dir → ℝ) := by
  funext i
  by_cases h : i = k
  · subst h; simp [ptR, unit]
  · simp [ptR, unit, h]

theorem norm_unit (k : Dir) : ‖(Pi.single k 1 : Dir → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]

/-! ## The tails -/

section Tails

variable {ℓ e : ℝ} {c : ℕ} {f : Fam N T T'} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f)
include hℓ h

omit hℓ in
theorem tl_smooth (L : ℕ) (τ : T) (τ' : T') (α β : LieIdx N) : ContDiff ℝ ∞ (tl' f L τ τ' α β) :=
  h.tail.smooth ((τ, τ', α, β), L)

theorem tl_bd {q : ℕ} (hq : e - q < 0) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L τ τ' α β x,
    ‖iteratedFDeriv ℝ q (tl' f L τ τ' α β) x‖ ≤ K * ((2 : ℝ) ^ L) ^ (e - q + δ) := by
  obtain ⟨K, hK, hb⟩ := h.sb_tail (fun _ => hℓ) hq
  obtain ⟨K', hK', hb'⟩ := Lg_le_rpow hℓ c hδ
  refine ⟨K * K', by positivity, fun L τ τ' α β x => (hb (τ, τ', α, β) L x).trans ?_⟩
  have hl := two_pow_pos' L
  calc K * ((2 : ℝ) ^ L) ^ (e - q) * Lg ℓ (2 ^ L) ^ c
      ≤ K * ((2 : ℝ) ^ L) ^ (e - q) * (K' * ((2 : ℝ) ^ L) ^ δ) := mul_le_mul_of_nonneg_left (hb' L) (by positivity)
    _ = _ := by rw [Real.rpow_add hl (e - q) δ]; ring

theorem tl_lip (hq : e - 1 < 0) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L τ τ' α β x y,
    |tl' f L τ τ' α β x - tl' f L τ τ' α β y| ≤ K * ((2 : ℝ) ^ L) ^ (e - 1 + δ) * ‖x - y‖ := by
  obtain ⟨K, hK, hb⟩ := tl_bd hℓ h (q := 1) (by simpa using hq) hδ
  refine ⟨K, hK, fun L τ τ' α β x y => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := tl' f L τ τ' α β) (s := Set.univ)
    (C := K * ((2 : ℝ) ^ L) ^ (e - 1 + δ)) (fun z _ => ((tl_smooth h L τ τ' α β).differentiable (by simp)) z)
    (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · rwa [Real.norm_eq_abs] at this
  · have := hb L τ τ' α β z
    rw [norm_iteratedFDeriv_one, Nat.cast_one] at this
    exact this

theorem tl_quad (hq : e - 2 < 0) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L τ τ' α β v d,
    |tl' f L τ τ' α β (v + d) - (tl' f L τ τ' α β v + fderiv ℝ (tl' f L τ τ' α β) v d)| ≤
      K * ((2 : ℝ) ^ L) ^ (e - 2 + δ) * ‖d‖ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := tl_bd hℓ h (q := 2) (by exact_mod_cast hq) hδ
  refine ⟨K, hK, fun L τ τ' α β v d => ?_⟩
  set g := tl' f L τ τ' α β
  have hg : ContDiff ℝ ∞ g := tl_smooth h L τ τ' α β
  have hg' : ContDiff ℝ ∞ fun y => g (v + y) := hg.comp (contDiff_const.add contDiff_id)
  have h1 := abs_sub_ta_le hg' (B₂ := K * ((2 : ℝ) ^ L) ^ (e - 2 + δ)) (fun x => by
    rw [iteratedFDeriv_comp_add_left]
    have := hb L τ τ' α β (v + x)
    push_cast at this
    exact this) (by positivity) d
  have e2 : fderiv ℝ (fun y => g (v + y)) 0 = fderiv ℝ g v := by rw [fderiv_comp_add_left, add_zero]
  rw [ta, e2] at h1
  simpa using h1

end Tails

/-- The product of `𝒟` with a tail. -/
theorem sz_DD0_l (a' : Lbl S' T') {ℓ e : ℝ} {c : ℕ} {f : Fam N Unit T'} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f)
    (hq : e - 1 < 0) {δ : ℝ} (hδ : 0 < δ) : Sz (e - 1 + δ) fun L => Lib.Resolvent.pp (DD0 N) (kk lkP a' (tl' f L)) := by
  obtain ⟨K, hK, hb⟩ := tl_lip hℓ h hq hδ
  refine ⟨K, hK, fun L s s' α β => ?_⟩
  show |Lib.Resolvent.pp (DD0 N) (kk lkP a' (tl' f L)) s s' α β| ≤ _
  rw [DD0_mul]
  show |tl' f L _ _ α β (lkP.pos s.tgt - a'.pos s') - tl' f L _ _ α β (lkP.pos s.1 - a'.pos s')| ≤ _
  refine (hb L _ _ α β _ _).trans (le_of_eq ?_)
  have : lkP.pos s.tgt - a'.pos s' - (lkP.pos s.1 - a'.pos s') = (Pi.single s.2 1 : Dir → ℝ) := by
    rw [pos_P, pos_P, Link.tgt, YMFlow.Lib.Misc.ptR_add, ptR_unit]; abel
  rw [this, norm_unit, mul_one]

theorem sz_DD0_r (a : Lbl S T) {ℓ e : ℝ} {c : ℕ} {f : Fam N T Dir} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f)
    (hq : e - 1 < 0) {δ : ℝ} (hδ : 0 < δ) : Sz (e - 1 + δ) fun L => Lib.Resolvent.pp (kk a lkL (tl' f L)) (DD0 N) := by
  obtain ⟨K, hK, hb⟩ := tl_lip hℓ h hq hδ
  refine ⟨Fintype.card Dir * K, by positivity, fun L s y α β => ?_⟩
  show |Lib.Resolvent.pp (kk a lkL (tl' f L)) (DD0 N) s y α β| ≤ _
  rw [mul_DD0, Matrix.sum_apply, mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => K * ((2 : ℝ) ^ L) ^ (e - 1 + δ))
    fun l _ => ?_).trans (le_of_eq ?_))
  · show |tl' f L _ l α β (a.pos s - midpt (y - unit l, l)) - tl' f L _ l α β (a.pos s - midpt (y, l))| ≤ _
    refine (hb L _ _ α β _ _).trans (le_of_eq ?_)
    have : a.pos s - midpt (y - unit l, l) - (a.pos s - midpt (y, l)) = (Pi.single l 1 : Dir → ℝ) := by
      simp only [midpt]
      rw [ptR_sub', ptR_unit]; abel
    rw [this, norm_unit, mul_one]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The properties of `𝒦` at `t = 0`: second moments, and it annihilates the affine fields. -/
structure KOk (K0 : Link ℤ → Link ℤ → LieEnd N) : Prop where
  sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ f γ β, (Summable fun e => |K0 e f γ β| * (1 + ‖midpt f - midpt e‖) ^ 2) ∧
    ∑' e, |K0 e f γ β| * (1 + ‖midpt f - midpt e‖) ^ 2 ≤ C
  aff : ∀ f γ β l (A : ℝ) (B : (Dir → ℝ) →L[ℝ] ℝ),
    HasSum (fun e => (if e.2 = l then A + B (midpt f - midpt e) else 0) * K0 e f γ β) 0

/-- The product of a tail with `𝒦`. -/
theorem sz_K (a : Lbl S T) {K0 : Link ℤ → Link ℤ → LieEnd N} (hk : KOk K0) {ℓ e : ℝ} {c : ℕ} {f : Fam N T Dir}
    (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f) (hq : e - 2 < 0) {δ : ℝ} (hδ : 0 < δ) :
    Sz (e - 2 + δ) fun L => Lib.Resolvent.pp (kk a lkL (tl' f L)) K0 := by
  obtain ⟨K, hK, hb⟩ := tl_quad hℓ h hq hδ
  obtain ⟨C, hC, hs⟩ := hk.sum
  refine ⟨Fintype.card (LieIdx N) * (K * C), by positivity, fun L s e' α β => ?_⟩
  set v := a.pos s - midpt e' with hv
  -- the affine part and the rest
  let Tm : Link ℤ → LieEnd N := fun e α γ =>
    tl' f L (a.ty s) e.2 α γ v + fderiv ℝ (tl' f L (a.ty s) e.2 α γ) v (midpt e' - midpt e)
  let Rm : S → Link ℤ → LieEnd N := fun s' e => kk a lkL (tl' f L) s e - Tm e
  have hT : ∀ a b, HasSum (fun e => (Tm e * K0 e e') a b) 0 := fun α β => by
    have h1 := hasSum_sum (s := Finset.univ) fun (γ : LieIdx N) _ => hasSum_sum (s := Finset.univ) fun (l : Dir) _ =>
      hk.aff e' γ β l (tl' f L (a.ty s) l α γ v) (fderiv ℝ (tl' f L (a.ty s) l α γ) v)
    simp only [Finset.sum_const_zero] at h1
    refine h1.congr_fun fun e => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_mul, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  set M := K * ((2 : ℝ) ^ L) ^ (e - 2 + δ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hR : ∀ e α γ, |Rm s e α γ| ≤ M * (1 + ‖midpt e' - midpt e‖) ^ 2 := fun e α γ => by
    have h1 := hb L (a.ty s) e.2 α γ v (midpt e' - midpt e)
    have h2 : v + (midpt e' - midpt e) = a.pos s - midpt e := by rw [hv]; abel
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2) hM0)
  have hu : ∀ β, Summable fun e => ∑ γ, M * (|K0 e e' γ β| * (1 + ‖midpt e' - midpt e‖) ^ 2) := fun β =>
    summable_sum fun γ _ => (hs e' γ β).1.mul_left _
  have hb1 : ∀ α β e, ∑ γ, |Rm s e α γ| * |K0 e e' γ β| ≤ ∑ γ, M * (|K0 e e' γ β| * (1 + ‖midpt e' - midpt e‖) ^ 2) :=
    fun α β e => Finset.sum_le_sum fun γ _ => (mul_le_mul_of_nonneg_right (hR e α γ) (abs_nonneg _)).trans
      (le_of_eq (by ring))
  have hR1 : ∀ a b, Summable fun e => (Rm s e * K0 e e') a b := fun a b =>
    Summable.of_norm_bounded (hu b) fun e => by
      rw [Matrix.mul_apply]
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => (abs_mul _ _).le)).trans (hb1 a b e)
  have e1 : Lib.Resolvent.pp (kk a lkL (tl' f L)) K0 s e' α β = Lib.Resolvent.pp Rm K0 s e' α β := by
    have hR2 : HasSum (fun e => Rm s e * K0 e e') (Lib.Resolvent.pp Rm K0 s e') :=
      (Pi.summable.2 fun a => Pi.summable.2 fun b => hR1 a b : Summable fun e => Rm s e * K0 e e').hasSum
    have hT2 : HasSum (fun e => Tm e * K0 e e') 0 := Pi.hasSum.2 fun a => Pi.hasSum.2 fun b => hT a b
    have h3 := hR2.add hT2
    rw [add_zero] at h3
    have h4 : (fun e => Rm s e * K0 e e' + Tm e * K0 e e') = fun e => kk a lkL (tl' f L) s e * K0 e e' := by
      funext e; rw [← add_mul]; congr 1; exact sub_add_cancel _ _
    rw [h4] at h3
    exact congrFun (congrFun h3.tsum_eq α) β
  show |Lib.Resolvent.pp (kk a lkL (tl' f L)) K0 s e' α β| ≤ _
  rw [e1]
  refine (pp_abs (hu β) (hb1 α β) hR1).trans ?_
  rw [Summable.tsum_finsetSum fun γ _ => (hs e' γ β).1.mul_left _]
  refine (Finset.sum_le_sum fun γ _ => ?_).trans (le_of_eq (Finset.sum_const (M * C)) |>.trans ?_)
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hs e' γ β).2 hM0
  · rw [Finset.card_univ, nsmul_eq_mul, hM]; ring_nf; rfl

end YMFlow.M3.Proofs.Generator
