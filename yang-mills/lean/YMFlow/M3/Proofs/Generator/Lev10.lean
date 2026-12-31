module

public import YMFlow.M3.Proofs.Generator.Lev9

/-!
# l.generator, helper: the two equations at `t = 0` pass to the limit
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ} {S S' S'' : Type}

/-- The entries of a product. -/
theorem pp_entry {f : S → S' → LieEnd N} {g : S' → S'' → LieEnd N} {s : S} {s'' : S''}
    (hs : Summable fun s' => f s s' * g s' s'') (α β : LieIdx N) : Lib.Resolvent.pp f g s s'' α β = ∑' s', (f s s' * g s' s'') α β :=
  (congrFun (tsum_apply (f := fun s' => (f s s' * g s' s'' : LieIdx N → LieIdx N → ℝ)) hs) β).trans
    (tsum_apply (Pi.summable.1 hs α))

/-- The size of a symbol against the weight of `𝒦`. -/
theorem sym_wt {ℓ : ℝ} (hℓ : 1 / 2 ≤ ℓ) {s : ℝ} (hs : s ≤ 1) (c : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v w : Dir → ℝ,
    (1 + ‖v + w‖) ^ s * Lg ℓ (1 + ‖v + w‖) ^ c ≤ C * (1 + ‖v‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
  obtain ⟨K, hK, h⟩ := log_pow_le one_pos c
  refine ⟨(ℓ + 2) ^ c * K, by positivity, fun v w => ?_⟩
  set a := 1 + ‖v + w‖ with ha
  have ha1 : 1 ≤ a := by linarith [norm_nonneg (v + w)]
  have h1 : Lg ℓ a ≤ (ℓ + 2) * (1 + Real.log a) := by
    have h2 : Real.log (2 + a) ≤ Real.log (3 * a) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have h4 := Real.log_nonneg ha1
    unfold Lg; nlinarith
  have h0 := one_le_Lg hℓ (by linarith : 0 ≤ a)
  have h5 : a ≤ (1 + ‖v‖) * (1 + ‖w‖) := by
    have := norm_add_le v w
    have := mul_nonneg (norm_nonneg v) (norm_nonneg w)
    rw [ha]; linarith
  calc a ^ s * Lg ℓ a ^ c ≤ a ^ (1 : ℝ) * ((ℓ + 2) * (1 + Real.log a)) ^ c :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le ha1 hs) (pow_le_pow_left₀ (by linarith) h1 c) (by positivity)
          (by positivity)
    _ ≤ a ^ (1 : ℝ) * ((ℓ + 2) ^ c * (K * a ^ (1 : ℝ))) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h a ha1) (by positivity)) (by positivity)
    _ = (ℓ + 2) ^ c * K * a ^ 2 := by rw [Real.rpow_one]; ring
    _ ≤ (ℓ + 2) ^ c * K * ((1 + ‖v‖) * (1 + ‖w‖)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h5 2) (by positivity)
    _ = _ := by ring

section LimK

variable {K0 : Link ℤ → Link ℤ → LieEnd N} (hk : KOk K0) {e : Link ℤ}
include hk

theorem sum_K {f : S → Link ℤ → LieEnd N} {s : S} {C : ℝ}
    (hf : ∀ e' α γ, |f s e' α γ| ≤ C * (1 + ‖midpt e - midpt e'‖) ^ 2) : (Summable fun e' => f s e' * K0 e' e) ∧
      ∀ β, Summable fun e' => ∑ γ, C * (|K0 e' e γ β| * (1 + ‖midpt e - midpt e'‖) ^ 2) := by
  obtain ⟨C', _, hs⟩ := hk.sum
  have hu : ∀ β, Summable fun e' => ∑ γ, C * (|K0 e' e γ β| * (1 + ‖midpt e - midpt e'‖) ^ 2) := fun β =>
    summable_sum fun γ _ => (hs e γ β).1.mul_left _
  refine ⟨Pi.summable.2 fun α => Pi.summable.2 fun β => Summable.of_norm_bounded (hu β) fun e' => ?_, hu⟩
  show ‖(f s e' * K0 e' e) α β‖ ≤ _
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hf e' α γ) (abs_nonneg _)).trans (le_of_eq (by ring))

/-- The products with `𝒦` pass to the limit. -/
theorem lim_K {F : ℕ → S → Link ℤ → LieEnd N} {F' : S → Link ℤ → LieEnd N} {s : S} {C : ℝ}
    (hb : ∀ L e' α γ, |F L s e' α γ| ≤ C * (1 + ‖midpt e - midpt e'‖) ^ 2)
    (hl : ∀ e' α γ, Tendsto (fun L => F L s e' α γ) atTop (𝓝 (F' s e' α γ))) (α β : LieIdx N) :
    Tendsto (fun L => Lib.Resolvent.pp (F L) K0 s e α β) atTop (𝓝 (Lib.Resolvent.pp F' K0 s e α β)) := by
  have hb' : ∀ e' α γ, |F' s e' α γ| ≤ C * (1 + ‖midpt e - midpt e'‖) ^ 2 := fun e' α γ =>
    le_of_tendsto (hl e' α γ).abs (Eventually.of_forall fun L => hb L e' α γ)
  simp only [fun L => pp_entry (sum_K hk (hb L)).1 α β, pp_entry (sum_K hk hb').1 α β]
  refine tendsto_tsum_of_dominated_convergence ((sum_K hk hb').2 β) (fun e' => ?_) (Eventually.of_forall fun L e' => ?_)
  · simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun γ _ => (hl e' α γ).mul_const _
  · rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hb L e' α γ) (abs_nonneg _)).trans (le_of_eq (by ring))

/-- `𝒦` annihilates the affine functions. -/
theorem aff_K (A : Dir → LieIdx N → LieIdx N → ℝ) (B : Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ) (x : Pt ℤ) :
    HasSum (fun e' => kk lkP lkL (aff A B) x e' * K0 e' e) 0 := by
  refine Pi.hasSum.2 fun α => Pi.hasSum.2 fun β => ?_
  have h1 := hasSum_sum (s := Finset.univ) fun (γ : LieIdx N) _ => hasSum_sum (s := Finset.univ) fun (l : Dir) _ =>
    hk.aff e γ β l (A l α γ + B l α γ (lkP.pos x - midpt e)) (B l α γ)
  simp only [Finset.sum_const_zero] at h1
  refine h1.congr_fun fun e' => ?_
  show (kk lkP lkL (aff A B) x e' * K0 e' e) α β = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_mul, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), add_assoc, ← map_add, sub_add_sub_cancel]
  rfl

theorem pp_sub_aff {f : Pt ℤ → Link ℤ → LieEnd N} {x : Pt ℤ} {C : ℝ} (A : Dir → LieIdx N → LieIdx N → ℝ)
    (B : Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ)
    (hb : ∀ e' α γ, |(f - kk lkP lkL (aff A B)) x e' α γ| ≤ C * (1 + ‖midpt e - midpt e'‖) ^ 2) :
    Lib.Resolvent.pp (f - kk lkP lkL (aff A B)) K0 x e = Lib.Resolvent.pp f K0 x e := by
  have h1 := (sum_K hk hb).1.hasSum.add (aff_K hk (e := e) A B x)
  rw [add_zero] at h1
  refine (h1.congr_fun fun e' => ?_).tsum_eq.symm
  rw [← add_mul]; congr 1; exact (sub_add_cancel _ _).symm

end LimK

/-- `𝒟` of an affine function. -/
theorem D_aff (A : Dir → LieIdx N → LieIdx N → ℝ) (B : Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ) (e e' : Link ℤ)
    (α β : LieIdx N) : Lib.Resolvent.pp (DD0 N) (kk lkP lkL (aff A B)) e e' α β = B e'.2 α β (Pi.single e.2 1) := by
  rw [DD0_mul]
  show (A e'.2 α β + B e'.2 α β (lkP.pos e.tgt - lkL.pos e')) - (A e'.2 α β + B e'.2 α β (lkP.pos e.1 - lkL.pos e')) = _
  rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right, pos_P, pos_P, Link.tgt, YMFlow.Lib.Misc.ptR_add,
    add_sub_cancel_left, ptR_unit]

/-- A function on the lattice which does not change under the short translations is constant. -/
theorem const_of_steps {E : Type} {P : Pt ℤ → E} (h : ∀ y u : Pt ℤ, ‖ptR u‖ ≤ 1 → P (y + u) = P y) (y : Pt ℤ) :
    P y = P 0 := by
  have key : ∀ (m : ℕ) (y : Pt ℤ), (∀ i, |y i| ≤ m) → P y = P 0 := fun m => by
    induction m with
    | zero => exact fun y hy => congrArg P (funext fun i => abs_nonpos_iff.1 (hy i))
    | succ m ih =>
      intro y hy
      have h1 := h (fun i => y i - (y i).sign) (fun i => (y i).sign) (by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        show ‖((Int.sign (y i) : ℤ) : ℝ)‖ ≤ 1
        rcases lt_trichotomy (y i) 0 with h | h | h
        · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
        · rw [h]; norm_num
        · rw [Int.sign_eq_one_of_pos h]; norm_num)
      have e1 : ((fun i => y i - (y i).sign) + fun i => (y i).sign : Pt ℤ) = y := funext fun i => sub_add_cancel _ _
      rw [e1] at h1
      rw [h1]
      refine ih _ fun i => ?_
      have h2 := hy i
      push_cast at h2
      show |y i - (y i).sign| ≤ m
      rw [abs_le] at h2 ⊢
      rcases lt_trichotomy (y i) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; constructor <;> omega
      · rw [h]; simp
      · rw [Int.sign_eq_one_of_pos h]; constructor <;> omega
  refine key (∑ i, (y i).natAbs) y fun i => ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun i => (y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- A coefficient with powers of the logarithm. -/
theorem Sym.smulLg {ι : Type} {ℓ : ι → ℝ} {e : ℝ} {c c' : ℕ} {f : ι → (Dir → ℝ) → ℝ} (hℓ : ∀ i, 1 / 2 ≤ ℓ i)
    (h : Sym ℓ e c f) {a : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A * Lg (ℓ i) 0 ^ c') :
    Sym ℓ e (c + c') (fun i x => a i * f i x) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  refine ⟨fun i => contDiff_const.mul (h.smooth i), fun q => A * K q, fun q => mul_nonneg hA (hK q), fun i q x => ?_⟩
  have e1 : iteratedFDeriv ℝ q (fun x => a i * f i x) x = a i • iteratedFDeriv ℝ q (f i) x :=
    iteratedFDeriv_const_smul_apply' (a := a i) ((h.smooth i).of_le (by exact_mod_cast le_top)).contDiffAt
  have h1 : Lg (ℓ i) 0 ^ c' ≤ Lg (ℓ i) ‖x‖ ^ c' :=
    pow_le_pow_left₀ (by linarith [one_le_Lg (hℓ i) le_rfl]) (Lg_mono le_rfl (norm_nonneg x)) c'
  rw [e1, norm_smul, Real.norm_eq_abs]
  calc |a i| * ‖iteratedFDeriv ℝ q (f i) x‖
      ≤ A * Lg (ℓ i) ‖x‖ ^ c' * (K q * (1 + ‖x‖) ^ (e - q) * Lg (ℓ i) ‖x‖ ^ c) :=
        mul_le_mul ((ha i).trans (mul_le_mul_of_nonneg_left h1 hA)) (hb i q x) (norm_nonneg _)
          (mul_nonneg hA (pow_nonneg (by linarith [one_le_Lg (hℓ i) (norm_nonneg x)]) _))
    _ = _ := by rw [pow_add]; ring

end YMFlow.M3.Proofs.Generator
