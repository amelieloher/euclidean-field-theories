module

public import YMFlow.M3.Proofs.Generator.Emb
public import YMFlow.M3.Proofs.Generator.Cut
public import YMFlow.Lib.Resolvent.XT1

/-!
# l.generator, helper: the kernels at `t = 0`

Real kernels `S → S' → LieEnd N`, their product `pp`; `z0 f` is the kernel with the single order `0`. Kernels given by
functions of the displacement of two links (`kLL`) and of a point and a link (`kPL`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' : Type}

/-- The kernel with the single order `0`. -/
def z0 (f : S → S' → LieEnd N) : TKer N S S' := fun n s s' => if n = 0 then f s s' else 0

/-- The transposed kernel at `t = 0`. -/
def aj (f : S → S' → LieEnd N) : S' → S → LieEnd N := fun s' s => (f s s').transpose

theorem z0_zero (f : S → S' → LieEnd N) : z0 f 0 = f := by funext s s'; exact if_pos rfl

theorem z0_ne (f : S → S' → LieEnd N) (n : Fin 3) (hn : n ≠ 0) (s : S) (s' : S') : z0 f n s s' = 0 := if_neg hn

theorem z0_inj {f g : S → S' → LieEnd N} (h : z0 f = z0 g) : f = g := by rw [← z0_zero f, h, z0_zero]

theorem z0_mul (f : S → S' → LieEnd N) (g : S' → S'' → LieEnd N) : (z0 f).mul (z0 g) = z0 (Lib.Resolvent.pp f g) := by
  funext n s s''
  rw [YMFlow.Lib.Resolvent.mul_zero_right _ _ (z0_ne g)]
  by_cases hn : n = 0
  · subst hn; rw [z0_zero, z0_zero, z0_zero]; rfl
  · rw [z0_ne _ n hn]; exact (tsum_congr fun s' => by rw [z0_ne _ n hn, zero_mul]).trans tsum_zero

theorem z0_adj (f : S → S' → LieEnd N) : (z0 f).adj = z0 (aj f) := by
  funext n s s'
  unfold TKer.adj z0
  split_ifs
  · rfl
  · exact Matrix.transpose_zero

theorem z0_add (f g : S → S' → LieEnd N) : z0 (f + g) = z0 f + z0 g := by
  funext n s s'
  show (if n = 0 then f s s' + g s s' else 0) = (if n = 0 then f s s' else 0) + if n = 0 then g s s' else 0
  split_ifs
  · rfl
  · exact (add_zero 0).symm

theorem z0_sub (f g : S → S' → LieEnd N) : z0 (f - g) = z0 f - z0 g := by
  funext n s s'
  show (if n = 0 then f s s' - g s s' else 0) = (if n = 0 then f s s' else 0) - if n = 0 then g s s' else 0
  split_ifs
  · rfl
  · exact (sub_zero 0).symm

theorem z0_one [DecidableEq S] : (z0 (fun s s' => if s = s' then 1 else 0) : TKer N S S) = TKer.one := by
  funext n s s'
  unfold z0 TKer.one
  by_cases h : n = 0 <;> simp [h]

/-! ## Symbols as kernels -/

/-- A bound for an entry of a kernel of the order `0` in the size of `T3`. -/
theorem n3_z0 (f : S → S' → LieEnd N) (p : S × LieIdx N) (q : S' × LieIdx N) :
    n3 (tl (z0 f).lab p q) = |f p.1 q.1 p.2 q.2| := by
  have e0 : tl (z0 f).lab p q 0 = f p.1 q.1 p.2 q.2 := by show z0 f 0 p.1 q.1 p.2 q.2 = _; rw [z0_zero]
  have e1 : tl (z0 f).lab p q 1 = 0 := by show z0 f 1 p.1 q.1 p.2 q.2 = 0; rw [z0_ne f 1 (by decide)]; rfl
  have e2 : tl (z0 f).lab p q 2 = 0 := by show z0 f 2 p.1 q.1 p.2 q.2 = 0; rw [z0_ne f 2 (by decide)]; rfl
  rw [n3, e0, e1, e2, abs_zero, add_zero, add_zero]

/-- A bounded kernel of finite range is local. -/
theorem ll_z0 {dS : SiteData S} {dS' : SiteData S'} {f : S → S' → LieEnd N} {B r : ℝ} (hB : ∀ s s' α β, |f s s' α β| ≤ B)
    (hr : ∀ s s', r < enorm4 (dS.pos s - dS'.pos s') → f s s' = 0) : LL (wS dS) (wS dS') (tl (z0 f).lab) := by
  refine ll_of_dist (m := 0) fun k => ⟨|B| * (1 + |r|) ^ k, by positivity, fun p q => ?_⟩
  rw [n3_z0, pow_zero, mul_one]
  by_cases h : r < enorm4 (dS.pos p.1 - dS'.pos q.1)
  · rw [hr _ _ h]
    show |(0 : ℝ)| * _ ≤ _
    rw [abs_zero, zero_mul]; positivity
  · have h1 : dd (dS.pos p.1) (dS'.pos q.1) ≤ 1 + |r| := by unfold dd; linarith [not_lt.1 h, le_abs_self r]
    have h0 := one_le_dd (dS.pos p.1) (dS'.pos q.1)
    exact mul_le_mul ((hB _ _ _ _).trans (le_abs_self B)) (pow_le_pow_left₀ (by linarith) h1 k) (by positivity)
      (abs_nonneg _)

/-- A kernel bounded by a power of the distance has polynomial growth. -/
theorem gg_z0 {dS : SiteData S} {dS' : SiteData S'} {f : S → S' → LieEnd N} {B : ℝ} {m : ℕ}
    (hB : ∀ s s' α β, |f s s' α β| ≤ B * (1 + enorm4 (dS.pos s - dS'.pos s')) ^ m) :
    GG (wS dS) (wS dS') (tl (z0 f).lab) := by
  refine ⟨m, |B|, abs_nonneg _, fun p q => ?_⟩
  rw [n3_z0, ← mul_pow]
  refine (hB _ _ _ _).trans (mul_le_mul (le_abs_self B) (pow_le_pow_left₀ ?_ ?_ m) ?_ (abs_nonneg _))
  · have := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1 - dS'.pos q.1); positivity
  · have h1 := dd_tri (dS.pos p.1) 0 (dS'.pos q.1)
    have h2 : dd (dS.pos p.1) 0 = 1 + enorm4 (dS.pos p.1) := by unfold dd; rw [sub_zero]
    have h3 : dd 0 (dS'.pos q.1) = 1 + enorm4 (dS'.pos q.1) := by
      unfold dd; rw [zero_sub, YMFlow.Lib.Taylor.enorm4_neg]
    rwa [h2, h3] at h1
  · have := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1 - dS'.pos q.1); positivity

variable {ι : Type} {ℓ : ι → ℝ} {e : ℝ} {c : ℕ}

/-- A symbol is bounded by a power, for each index. -/
theorem Sym.poly_u {f : ι → (Dir → ℝ) → ℝ} (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ e c f) :
    ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧ ∀ i x, |f i x| ≤ K * (ℓ i + 2) ^ c * (1 + enorm4 x) ^ m := by
  obtain ⟨K, hK, hb⟩ := h.abs_le
  obtain ⟨m, hm⟩ := exists_nat_ge e
  have h1 : ∀ i, ∀ r : ℝ, 0 ≤ r → Lg (ℓ i) r ≤ (ℓ i + 2) * (1 + r) := fun i r hr => by
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + r by linarith)
    have h3 := hℓ i
    unfold Lg; nlinarith
  refine ⟨K, m + c, hK, fun i x => ?_⟩
  have hn := norm_nonneg x
  have hx := YMFlow.Lib.Poly.norm_le_enorm4 x
  have h3 := hℓ i
  calc |f i x| ≤ K * (1 + ‖x‖) ^ e * Lg (ℓ i) ‖x‖ ^ c := hb i x
    _ ≤ K * (1 + ‖x‖) ^ m * ((ℓ i + 2) * (1 + ‖x‖)) ^ c := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hK) (pow_le_pow_left₀ ?_ (h1 i _ hn) c) ?_ (by positivity)
        · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hm
        · linarith [one_le_Lg (hℓ i) hn]
        · exact pow_nonneg (by linarith [one_le_Lg (hℓ i) hn]) _
    _ = K * (ℓ i + 2) ^ c * (1 + ‖x‖) ^ (m + c) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := by gcongr

theorem Sym.poly {f : ι → (Dir → ℝ) → ℝ} (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (h : Sym ℓ e c f) (i : ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ m : ℕ, ∀ x, |f i x| ≤ B * (1 + enorm4 x) ^ m := by
  obtain ⟨K, m, hK, hb⟩ := h.poly_u hℓ
  exact ⟨K * (ℓ i + 2) ^ c, by have := hℓ i; positivity, m, hb i⟩

end YMFlow.M3.Proofs.Generator
