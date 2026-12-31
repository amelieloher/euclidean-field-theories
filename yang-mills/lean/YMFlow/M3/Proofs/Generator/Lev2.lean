module

public import YMFlow.M3.Proofs.Generator.Lev1
public import YMFlow.M3.Proofs.Generator.Conv

/-!
# l.generator, helper: sizes of the truncated kernels at `t = 0`

`Lbl S T`: the labels `S` are `ℤ⁴ × T` with offsets. `Sz s F`: the entries of `F L` are at most `K 2^{Ls}`; `L1r`, `L1c`:
the same for the sums of the absolute values over a row and over a column.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ} {S S' S'' T T' T'' : Type}

/-- Labels which are points of `ℤ⁴` with a type and an offset. -/
structure Lbl (S T : Type) where
  eq : S ≃ Pt ℤ × T
  off : T → Dir → ℝ
  off_le : ∀ τ, ‖off τ‖ ≤ 1 / 2

namespace Lbl

/-- The position of a label. -/
def pos (a : Lbl S T) (s : S) : Dir → ℝ := ptR (a.eq s).1 + a.off (a.eq s).2

/-- The type of a label. -/
def ty (a : Lbl S T) (s : S) : T := (a.eq s).2

/-- The label of the type `τ` at the point `z`. -/
def mk' (a : Lbl S T) (z : Pt ℤ) (τ : T) : S := a.eq.symm (z, τ)

/-- The translates of a label. -/
def sh (a : Lbl S T) (u : Pt ℤ) (s : S) : S := a.mk' ((a.eq s).1 + u) (a.ty s)

theorem pos_mk (a : Lbl S T) (z : Pt ℤ) (τ : T) : a.pos (a.mk' z τ) = ptR z + a.off τ := by simp [pos, mk']

theorem ty_mk (a : Lbl S T) (z : Pt ℤ) (τ : T) : a.ty (a.mk' z τ) = τ := by simp [ty, mk']

theorem ty_sh (a : Lbl S T) (u : Pt ℤ) (s : S) : a.ty (a.sh u s) = a.ty s := a.ty_mk _ _

theorem pos_sh (a : Lbl S T) (u : Pt ℤ) (s : S) : a.pos (a.sh u s) = a.pos s + ptR u := by
  rw [sh, pos_mk, YMFlow.Lib.Misc.ptR_add]
  unfold pos ty; abel

theorem sh_sh (a : Lbl S T) (u v : Pt ℤ) (s : S) : a.sh u (a.sh v s) = a.sh (v + u) s := by
  simp [sh, mk', ty, add_assoc]

theorem sh_zero (a : Lbl S T) (s : S) : a.sh 0 s = s := by simp [sh, mk', ty]

/-- The translation as a permutation. -/
def shE (a : Lbl S T) (u : Pt ℤ) : S ≃ S where
  toFun := a.sh u
  invFun := a.sh (-u)
  left_inv s := by rw [sh_sh, add_neg_cancel, sh_zero]
  right_inv s := by rw [sh_sh, neg_add_cancel, sh_zero]

end Lbl

/-- The kernel of a family of functions of the displacement. -/
def kk (a : Lbl S T) (a' : Lbl S' T') (f : T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) : S → S' → LieEnd N :=
  fun s s' α β => f (a.ty s) (a'.ty s') α β (a.pos s - a'.pos s')

/-- Invariance under the translations. -/
def TI (a : Lbl S T) (a' : Lbl S' T') (F : S → S' → LieEnd N) : Prop := ∀ u s s', F (a.sh u s) (a'.sh u s') = F s s'

theorem ti_kk (a : Lbl S T) (a' : Lbl S' T') (f : T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) : TI a a' (kk a a' f) :=
  fun u s s' => by
    funext α β
    unfold kk
    rw [a.ty_sh, a'.ty_sh, a.pos_sh, a'.pos_sh, add_sub_add_right_eq_sub]

theorem TI.pp {a : Lbl S T} {a' : Lbl S' T'} {a'' : Lbl S'' T''} {F : S → S' → LieEnd N} {G : S' → S'' → LieEnd N}
    (hF : TI a a' F) (hG : TI a' a'' G) : TI a a'' (Lib.Resolvent.pp F G) := fun u s s'' => by
  unfold Lib.Resolvent.pp
  rw [← (a'.shE u).tsum_eq]
  exact tsum_congr fun s' => by
    show F (a.sh u s) (a'.sh u s') * G (a'.sh u s') (a''.sh u s'') = _
    rw [hF, hG]

theorem TI.aj {a : Lbl S T} {a' : Lbl S' T'} {F : S → S' → LieEnd N} (hF : TI a a' F) : TI a' a (aj F) :=
  fun u s s' => congrArg Matrix.transpose (hF u s' s)

theorem TI.add {a : Lbl S T} {a' : Lbl S' T'} {F G : S → S' → LieEnd N} (hF : TI a a' F) (hG : TI a a' G) :
    TI a a' (F + G) := fun u s s' => congrArg₂ (· + ·) (hF u s s') (hG u s s')

theorem TI.sub {a : Lbl S T} {a' : Lbl S' T'} {F G : S → S' → LieEnd N} (hF : TI a a' F) (hG : TI a a' G) :
    TI a a' (F - G) := fun u s s' => congrArg₂ (· - ·) (hF u s s') (hG u s s')

/-! ## Sizes -/

/-- The entries are at most `K 2^{Ls}`. -/
def Sz (r : ℝ) (F : ℕ → S → S' → LieEnd N) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ) s s' α β, |F L s s' α β| ≤ K * ((2 : ℝ) ^ L) ^ r

/-- The sums of the absolute values over the rows are at most `K 2^{Ls}`. -/
def L1r (r : ℝ) (F : ℕ → S → S' → LieEnd N) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ) s α β, (Summable fun s' => |F L s s' α β|) ∧ ∑' s', |F L s s' α β| ≤ K * ((2 : ℝ) ^ L) ^ r

/-- The sums of the absolute values over the columns are at most `K 2^{Ls}`. -/
def L1c (r : ℝ) (F : ℕ → S → S' → LieEnd N) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ) s' α β, (Summable fun s => |F L s s' α β|) ∧ ∑' s, |F L s s' α β| ≤ K * ((2 : ℝ) ^ L) ^ r

theorem L1r.aj {r : ℝ} {F : ℕ → S → S' → LieEnd N} (h : L1r r F) : L1c r fun L => aj (F L) := by
  obtain ⟨K, hK, h⟩ := h; exact ⟨K, hK, fun L s α β => h L s β α⟩

theorem Sz.aj {r : ℝ} {F : ℕ → S → S' → LieEnd N} (h : Sz r F) : Sz r fun L => aj (F L) := by
  obtain ⟨K, hK, h⟩ := h; exact ⟨K, hK, fun L s s' α β => h L s' s β α⟩

theorem Sz.add {r : ℝ} {F G : ℕ → S → S' → LieEnd N} (h : Sz r F) (h' : Sz r G) : Sz r fun L => F L + G L := by
  obtain ⟨K, hK, h⟩ := h; obtain ⟨K', hK', h'⟩ := h'
  refine ⟨K + K', by positivity, fun L s s' α β => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h L s s' α β) (h' L s s' α β)

theorem Sz.sub {r : ℝ} {F G : ℕ → S → S' → LieEnd N} (h : Sz r F) (h' : Sz r G) : Sz r fun L => F L - G L := by
  obtain ⟨K, hK, h⟩ := h; obtain ⟨K', hK', h'⟩ := h'
  refine ⟨K + K', by positivity, fun L s s' α β => (abs_sub _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h L s s' α β) (h' L s s' α β)

theorem Sz.mono {r t : ℝ} {F : ℕ → S → S' → LieEnd N} (h : Sz r F) (hrt : r ≤ t) : Sz t F := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, fun L s s' α β => (h L s s' α β).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_two_pow' L) hrt) hK)⟩

/-- A negative size tends to `0`. -/
theorem Sz.lim {r : ℝ} {F : ℕ → S → S' → LieEnd N} (h : Sz r F) (hr : r < 0) (s : S) (s' : S') (α β : LieIdx N) :
    Tendsto (fun L => F L s s' α β) atTop (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := h
  refine squeeze_zero_norm (fun L => h L s s' α β) ?_
  have h1 : Tendsto (fun L : ℕ => ((2 : ℝ) ^ L)) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h2 := (tendsto_rpow_neg_atTop (neg_pos.2 hr)).comp h1
  simpa using h2.const_mul K

/-- The entry of a product. -/
theorem pp_abs {f : S → S' → LieEnd N} {g : S' → S'' → LieEnd N} {s : S} {s'' : S''} {α β : LieIdx N} {u : S' → ℝ}
    (hu : Summable u) (h : ∀ s', ∑ γ, |f s s' α γ| * |g s' s'' γ β| ≤ u s')
    (hs : ∀ a b, Summable fun s' => (f s s' * g s' s'') a b) : |Lib.Resolvent.pp f g s s'' α β| ≤ ∑' s', u s' := by
  have hs0 : Summable fun s' => f s s' * g s' s'' := Pi.summable.2 fun a => Pi.summable.2 fun b => hs a b
  have e1 : Lib.Resolvent.pp f g s s'' α β = ∑' s', (f s s' * g s' s'') α β :=
    (congrFun (tsum_apply (f := fun s' => (f s s' * g s' s'' : LieIdx N → LieIdx N → ℝ)) hs0) β).trans
      (tsum_apply (Pi.summable.1 hs0 α))
  have h1 : ∀ s', |(f s s' * g s' s'') α β| ≤ u s' := fun s' => by
    rw [Matrix.mul_apply]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => (abs_mul _ _).le)).trans (h s')
  rw [e1]
  have h2 : Summable fun s' => ‖(f s s' * g s' s'') α β‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 hu
  exact (norm_tsum_le_tsum_norm h2).trans (h2.tsum_le_tsum h1 hu)

theorem Sz.mul_c {r t : ℝ} {F : ℕ → S → S' → LieEnd N} {G : ℕ → S' → S'' → LieEnd N} (hF : Sz r F) (hG : L1c t G) :
    Sz (r + t) fun L => Lib.Resolvent.pp (F L) (G L) := by
  obtain ⟨K, hK, h⟩ := hF; obtain ⟨K', hK', h'⟩ := hG
  refine ⟨K * (Fintype.card (LieIdx N) * K'), by positivity, fun L s s'' α β => ?_⟩
  have hl := two_pow_pos' L
  have hs : ∀ β, Summable fun s' => ∑ γ, K * ((2 : ℝ) ^ L) ^ r * |G L s' s'' γ β| := fun β =>
    summable_sum fun γ _ => (h' L s'' γ β).1.mul_left _
  have hb : ∀ α β s', ∑ γ, |F L s s' α γ| * |G L s' s'' γ β| ≤ ∑ γ, K * ((2 : ℝ) ^ L) ^ r * |G L s' s'' γ β| :=
    fun α β s' => Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_right (h L s s' α γ) (abs_nonneg _)
  refine (pp_abs (hs β) (hb α β) fun a b => Summable.of_norm_bounded (hs b) fun s' => ?_).trans ?_
  · rw [Matrix.mul_apply]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => (abs_mul _ _).le)).trans (hb a b s')
  · rw [Summable.tsum_finsetSum fun γ _ => (h' L s'' γ β).1.mul_left _]
    calc ∑ γ, ∑' s', K * ((2 : ℝ) ^ L) ^ r * |G L s' s'' γ β|
        ≤ ∑ _γ : LieIdx N, K * ((2 : ℝ) ^ L) ^ r * (K' * ((2 : ℝ) ^ L) ^ t) := by
          refine Finset.sum_le_sum fun γ _ => ?_
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (h' L s'' γ β).2 (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.rpow_add hl]; ring

theorem pp_aj (f : S → S' → LieEnd N) (g : S' → S'' → LieEnd N) : aj (Lib.Resolvent.pp f g) = Lib.Resolvent.pp (aj g) (aj f) := by
  funext s'' s
  show (∑' s', f s s' * g s' s'').transpose = ∑' s', (g s' s'').transpose * (f s s').transpose
  rw [Matrix.transpose_tsum]
  exact tsum_congr fun s' => Matrix.transpose_mul _ _

theorem Sz.mul_r {r t : ℝ} {F : ℕ → S → S' → LieEnd N} {G : ℕ → S' → S'' → LieEnd N} (hF : L1r t F) (hG : Sz r G) :
    Sz (r + t) fun L => Lib.Resolvent.pp (F L) (G L) := by
  have := (hG.aj.mul_c hF.aj).aj
  have e : (fun L => Generator.aj (Lib.Resolvent.pp (Generator.aj (G L)) (Generator.aj (F L)))) = fun L => Lib.Resolvent.pp (F L) (G L) := by
    funext L; rw [← pp_aj]; rfl
  rwa [e] at this

/-! ## Truncated symbols -/

/-- A power of the logarithm against a small power of the scale, at a fixed radius. -/
theorem Lg_le_rpow {ℓ : ℝ} (hℓ : 1 / 2 ≤ ℓ) (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℕ, Lg ℓ (2 ^ L) ^ c ≤ K * ((2 : ℝ) ^ L) ^ δ := by
  obtain ⟨K, hK, h⟩ := log_pow_le hδ c
  refine ⟨(ℓ + 2) ^ c * K, by positivity, fun L => ?_⟩
  have hl := one_le_two_pow' L
  have h1 : Lg ℓ (2 ^ L) ≤ (ℓ + 2) * (1 + Real.log (2 ^ L)) := by
    have h2 : Real.log (2 + 2 ^ L) ≤ Real.log (3 * 2 ^ L) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have h4 := Real.log_nonneg hl
    unfold Lg; nlinarith
  calc Lg ℓ (2 ^ L) ^ c ≤ ((ℓ + 2) * (1 + Real.log (2 ^ L))) ^ c :=
        pow_le_pow_left₀ (by linarith [one_le_Lg hℓ (two_pow_pos' L).le]) h1 c
    _ = (ℓ + 2) ^ c * (1 + Real.log (2 ^ L)) ^ c := mul_pow _ _ _
    _ ≤ (ℓ + 2) ^ c * (K * ((2 : ℝ) ^ L) ^ δ) := mul_le_mul_of_nonneg_left (h _ hl) (by positivity)
    _ = _ := by ring

end YMFlow.M3.Proofs.Generator
