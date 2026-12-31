module

public import YMFlow.M3.Proofs.Kernels.RayPG

/-!
# l.kernels, helper: `g ⊛ v - v ⊛ g → 0` along the rays

`v` has order zero only, with the moments `0`, `μ[o = some a, τ' = none, γ = δ]`, `0` of orders `0, 1, 2` (the lattice
gradient). The terms with a limit add up to the identity `G̊D = DS̊` of the continuum.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ} {X : Lie N} {p v : ℕ → Us → Us → LieEnd N} {F h : EntF N}

/-- The first moments of `v`. -/
def MM (μ : ℂ) (a : Dir) (o τ' : Option Dir) (γ δ : LieIdx N) : ℂ := if o = some a ∧ τ' = none ∧ γ = δ then μ else 0

/-- The data of `v`. -/
structure VData (v : ℕ → Us → Us → LieEnd N) (μ : ℂ) : Prop where
  tik : ∀ n, TIK padL padL (v n)
  mom : ∀ n, MomK padL padL (v n)
  hi : ∀ n, 1 ≤ n → v n = 0
  m0 : ∀ o τ' γ δ, ∑' y, cKer padL padL (v 0) o τ' γ δ y = 0
  m1 : ∀ o τ' γ δ a, ∑' y, cKer padL padL (v 0) o τ' γ δ y * (uU o τ' y a : ℂ) = MM μ a o τ' γ δ
  m2 : ∀ o τ' γ δ a b, ∑' y, cKer padL padL (v 0) o τ' γ δ y * (uU o τ' y a : ℂ) * (uU o τ' y b : ℂ) = 0

/-- One term of the mirror convolution. -/
def TR (X : Lie N) (v : ℕ → Us → Us → LieEnd N) (V : EntF N) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ)
    (e a b : ℕ) (n : ℕ) : ℂ :=
  ∑ γ, ∑ δ, ∑ τ', (((adMat X ^ e) α γ : ℝ) : ℂ) *
    ((-1) ^ e * Inn (cKer padL padL (v b) τ' o'' δ β) (uU τ' o'') (V a o τ' γ δ) e d n)

lemma rayOK' {o o'' : Option Dir} {d : Dir → ℝ} (hd : d ∈ cosU o o'') (τ' : Option Dir) : RayOK (uU τ' o'') d :=
  fun n y => by
    have h1 := coset_subR padL padL padL τ' (rayD_mem (latInv_coset padL padL o o'') hd n) y
    rcases cosU_dich h1 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

lemma HHR_ray (hv : ∀ n, TIK padL padL (v n)) {G V : EntF N}
    (hGV : ∀ n ≤ 2, ∀ o o' δ β, ∀ d ∈ cosU o o', G n o o' δ β d = V n o o' δ β d)
    {m : ℕ} (hm : m ≤ 2) (o o'' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o'') (n : ℕ) :
    HHR X v G m o o'' α β (rayD d n) =
      ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), TR X v V o o'' α β d e a (m - e - a) n := by
  unfold HHR TR
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun τ' _ => ?_
  rw [Finset.mem_range] at he ha
  congr 1
  rw [cKerR_eq (hv _), Inn, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [hGV _ (by omega) _ _ _ _ _ (coset_subR padL padL padL τ' (rayD_mem (latInv_coset padL padL o o'') hd n) y)]
  push_cast; ring

/-- The limit of one term from the limits of the sums. -/
lemma TR_tendsto {V : EntF N} {o o'' : Option Dir} {α β : LieIdx N} {d : Dir → ℝ} {e a b : ℕ}
    (L : LieIdx N → LieIdx N → Option Dir → ℕ → ℂ)
    (hL : ∀ γ δ τ', Tendsto (fun n => Inn (cKer padL padL (v b) τ' o'' δ β) (uU τ' o'') (V a o τ' γ δ) e d n - L γ δ τ' n)
      atTop (𝓝 0)) :
    Tendsto (fun n => TR X v V o o'' α β d e a b n - ∑ γ, ∑ δ, ∑ τ', (((adMat X ^ e) α γ : ℝ) : ℂ) *
      ((-1) ^ e * L γ δ τ' n)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (s := Finset.univ) fun γ _ => tendsto_finsetSum (s := Finset.univ) fun δ _ =>
    tendsto_finsetSum (s := Finset.univ) fun τ' _ =>
      ((hL γ δ τ').const_mul ((-1 : ℂ) ^ e)).const_mul (((adMat X ^ e) α γ : ℝ) : ℂ)
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr fun n => ?_
  unfold TR
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma TR_zero {V : EntF N} {o o'' : Option Dir} {α β : LieIdx N} {d : Dir → ℝ} {e a b : ℕ}
    (hL : ∀ γ δ τ', Tendsto (Inn (cKer padL padL (v b) τ' o'' δ β) (uU τ' o'') (V a o τ' γ δ) e d) atTop (𝓝 0)) :
    Tendsto (TR X v V o o'' α β d e a b) atTop (𝓝 0) := by
  have h := TR_tendsto (X := X) (α := α) (L := fun _ _ _ _ => 0) (fun γ δ τ' => by simpa using hL γ δ τ')
  simpa using h

lemma Inn_hi {b : ℕ} (hb : v b = 0) (o τ' : Option Dir) (γ δ : LieIdx N) (u : Pt ℤ → Dir → ℝ) (U : (Dir → ℝ) → ℂ) (e : ℕ)
    (d : Dir → ℝ) (n : ℕ) : Inn (cKer padL padL (v b) o τ' γ δ) u U e d n = 0 := by
  unfold Inn
  rw [hb]
  simp [cKer]

/-! ## The leading terms -/

/-- The limit of the terms of `g ⊛ v`. -/
def LdR (X : Lie N) (μ : ℂ) (V : EntF N) (o o'' : Option Dir) (α β : LieIdx N) (d x : Dir → ℝ) : ℂ :=
  (∑ γ, ∑ δ, ∑ τ', (((adMat X ^ 0) α γ : ℝ) : ℂ) * ((-1) ^ 0 * -∑ a, MM μ a τ' o'' δ β * pd a (V 2 o τ' γ δ) x)) +
    ∑ γ, ∑ δ, ∑ τ', (((adMat X ^ 1) α γ : ℝ) : ℂ) * ((-1) ^ 1 *
      ((1 / 2) * (MM μ 0 τ' o'' δ β * (d 1 : ℂ) - MM μ 1 τ' o'' δ β * (d 0 : ℂ)) * V 1 o τ' γ δ x))

/-- The limit of the terms of `v ⊛ g`. -/
def LdL (X : Lie N) (μ : ℂ) (V : EntF N) (o o'' : Option Dir) (α β : LieIdx N) (d x : Dir → ℝ) : ℂ :=
  (∑ γ, ∑ δ, ∑ τ', (((adMat X ^ 0) α γ : ℝ) : ℂ) * -∑ a, MM μ a o τ' γ δ * pd a (V 2 τ' o'' δ β) x) +
    ∑ γ, ∑ δ, ∑ τ', (((adMat X ^ 1) α γ : ℝ) : ℂ) *
      ((1 / 2) * (MM μ 0 o τ' γ δ * (d 1 : ℂ) - MM μ 1 o τ' γ δ * (d 0 : ℂ)) * V 1 τ' o'' δ β x)

lemma LdR_none (X : Lie N) (μ : ℂ) (V : EntF N) (o : Option Dir) (α β : LieIdx N) (d x : Dir → ℝ) :
    LdR X μ V o none α β d x = -(μ * ∑ a, pd a (V 2 o (some a) α β) x) - ∑ γ, ((adMat X α γ : ℝ) : ℂ) *
      ((1 / 2) * μ * ((d 1 : ℂ) * V 1 o (some 0) γ β x - (d 0 : ℂ) * V 1 o (some 1) γ β x)) := by
  unfold LdR
  simp only [← Finset.mul_sum, pow_zero (-1 : ℂ), one_mul]
  rw [sum_Aone (fun γ => ∑ δ, ∑ τ', -∑ a, MM μ a τ' none δ β * pd a (V 2 o τ' γ δ) x) X α]
  have h1 : ∀ γ, (∑ δ, ∑ τ', -∑ a, MM μ a τ' none δ β * pd a (V 2 o τ' γ δ) x) =
      -(μ * ∑ a, pd a (V 2 o (some a) γ β) x) := fun γ => by
    rw [Finset.sum_eq_single β, Fintype.sum_option]
    · have e0 : ∀ a, MM (N := N) μ a none none β β = 0 := fun a => by simp [MM]
      have e1 : ∀ a b, MM (N := N) μ a (some b) none β β = if a = b then μ else 0 := fun a b => by
        simp [MM, eq_comm]
      simp only [e0, e1, ite_mul, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]
      simp [Finset.mul_sum]
    · intro δ _ hδ
      refine Finset.sum_eq_zero fun τ' _ => ?_
      rw [Finset.sum_eq_zero fun a _ => by simp [MM, hδ], neg_zero]
    · simp
  have h2 : ∀ γ, (∑ δ, ∑ τ', (1 / 2) * (MM μ 0 τ' none δ β * (d 1 : ℂ) - MM μ 1 τ' none δ β * (d 0 : ℂ)) *
      V 1 o τ' γ δ x) = (1 / 2) * μ * ((d 1 : ℂ) * V 1 o (some 0) γ β x - (d 0 : ℂ) * V 1 o (some 1) γ β x) := fun γ => by
    rw [Finset.sum_eq_single β, Fintype.sum_option]
    · simp [MM, Fin.sum_univ_four]; ring
    · intro δ _ hδ
      exact Finset.sum_eq_zero fun τ' _ => by simp [MM, hδ]
    · simp
  simp only [pow_one, h1, h2]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun γ _ => by ring

lemma LdR_some (X : Lie N) (μ : ℂ) (V : EntF N) (o : Option Dir) (j : Dir) (α β : LieIdx N) (d x : Dir → ℝ) :
    LdR X μ V o (some j) α β d x = 0 := by
  simp [LdR, MM]

lemma LdL_some (X : Lie N) (μ : ℂ) (V : EntF N) (i : Dir) (o'' : Option Dir) (α β : LieIdx N) (d x : Dir → ℝ) :
    LdL X μ V (some i) o'' α β d x = -(μ * pd i (V 2 none o'' α β) x) + ∑ γ, ((adMat X α γ : ℝ) : ℂ) *
      ((1 / 2) * μ * ((if i = 0 then (d 1 : ℂ) else 0) - (if i = 1 then (d 0 : ℂ) else 0)) * V 1 none o'' γ β x) := by
  unfold LdL
  simp only [← Finset.mul_sum]
  rw [sum_Aone (fun γ => ∑ δ, ∑ τ', -∑ a, MM μ a (some i) τ' γ δ * pd a (V 2 τ' o'' δ β) x) X α]
  have h1 : (∑ δ, ∑ τ', -∑ a, MM μ a (some i) τ' α δ * pd a (V 2 τ' o'' δ β) x) = -(μ * pd i (V 2 none o'' α β) x) := by
    rw [Finset.sum_eq_single α, Fintype.sum_option]
    · simp [MM]
    · intro δ _ hδ
      refine Finset.sum_eq_zero fun τ' _ => ?_
      rw [Finset.sum_eq_zero fun a _ => by simp [MM, hδ.symm], neg_zero]
    · simp
  have h2 : ∀ γ, (∑ δ, ∑ τ', (1 / 2) * (MM μ 0 (some i) τ' γ δ * (d 1 : ℂ) - MM μ 1 (some i) τ' γ δ * (d 0 : ℂ)) *
      V 1 τ' o'' δ β x) = (1 / 2) * μ * ((if i = 0 then (d 1 : ℂ) else 0) - (if i = 1 then (d 0 : ℂ) else 0)) *
        V 1 none o'' γ β x := fun γ => by
    rw [Finset.sum_eq_single γ, Fintype.sum_option]
    · simp [MM]
      left
      split_ifs <;> ring
    · intro δ _ hδ
      exact Finset.sum_eq_zero fun τ' _ => by simp [MM, hδ.symm]
    · simp
  rw [h1]
  simp only [pow_one, h2]

lemma LdL_none (X : Lie N) (μ : ℂ) (V : EntF N) (o'' : Option Dir) (α β : LieIdx N) (d x : Dir → ℝ) :
    LdL X μ V none o'' α β d x = 0 := by
  simp [LdL, MM]

/-! ## The identity of the continuum -/

/-- `EX` as a function of the entries. -/
def EXF (X : Lie N) (R : ℝ) : EntF N := fun n o o' δ β => EX X R n (o, δ) (o', β)

lemma EXF_off (X : Lie N) (R : ℝ) (n : ℕ) (i : Dir) (δ β : LieIdx N) : EXF X R n none (some i) δ β = 0 ∧
    EXF X R n (some i) none δ β = 0 := by
  have h1 : ∀ o, OmU none o = 0 := fun o => by cases o <;> rfl
  have h2 : ∀ o, OmU o none = 0 := fun o => by cases o <;> rfl
  constructor <;> funext d <;> rcases n with _ | _ | _ | n <;> simp [EXF, EX, W2, Om2, prp, dO, h1, h2]

lemma pd_zero' (a : Dir) (x : Dir → ℝ) : pd a (0 : (Dir → ℝ) → ℂ) x = 0 := by simp [pd]

lemma pd_Qf (R : ℝ) (a : Dir) {x : Dir → ℝ} (hx : x ∈ Uo) : pd a (Qf R) x = (x a : ℂ) * (vs R x / 2 - 1 / 12) := by
  have hv := (isCl_vs R).1
  have c1 := contDiff_esqC.contDiffOn (s := Uo)
  have e : Qf R = fun d => (1 / 4) * (esqC d * vs R d) + (-(1 / 6)) * esqC d := by funext d; unfold Qf; ring
  have t1 := contDiffOn_const (c := (1 / 4 : ℂ)) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul (c1.mul hv)
  have t2 := contDiffOn_const (c := (-(1 / 6) : ℂ)) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul c1
  have h1 := rad_mulU 0 hx
  have h0 : rad 0 x = 1 := by simp [rad]
  rw [h0] at h1
  rw [e, pd_addU t1 t2 a hx, pd_cmulU (c1.mul hv) _ a hx, pd_cmulU c1 _ a hx, pd_mul_at (diffU c1 hx) (diffU hv hx),
    pd_esqC, pd_vs R hx]
  linear_combination (x a : ℂ) / 4 * h1

/-- `Σ_a ∂_a W₂(i,a) = ∂_i Z + ½ς(Ω²x)_i`. -/
lemma div_W2 (R : ℝ) (i : Dir) {x : Dir → ℝ} (hx : x ∈ Uo) : ∑ a : Dir, pd a (W2 R (some i) (some a)) x =
    pd i (Zf R) x + vs R x / 2 * ∑ a : Dir, Om2 (some i) (some a) * (x a : ℂ) := by
  have cZ := (isCl_Zf R).1
  have cQ := (isCl_Qf R).1
  have hs : ∀ o x, DifferentiableAt ℝ (prp o) x := fun o x => ((contDiff_prp o).differentiable (by norm_num)) x
  have cP : ∀ a : Dir, ContDiffOn ℝ ∞ (fun d => prp (some i) d * prp (some a) d) Uo := fun a =>
    ((contDiff_prp _).mul (contDiff_prp _)).contDiffOn
  have h : ∀ a : Dir, pd a (W2 R (some i) (some a)) x = dO (some i) (some a) * pd a (Zf R) x +
      (Om2 (some i) (some a) * ((x a : ℂ) * (vs R x / 2 - 1 / 12)) +
        (1 / 12) * ((OmU (some i) (some a) : ℂ) * prp (some a) x)) := fun a => by
    have e : W2 R (some i) (some a) = fun d => dO (some i) (some a) * Zf R d + (Om2 (some i) (some a) * Qf R d +
        (1 / 12) * (prp (some i) d * prp (some a) d)) := by funext d; unfold W2; ring
    have t1 := contDiffOn_const (c := dO (some i) (some a)) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul cZ
    have t2 := contDiffOn_const (c := Om2 (some i) (some a)) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul cQ
    have t3 := contDiffOn_const (c := (1 / 12 : ℂ)) (s := Uo) (𝕜 := ℝ) (n := ∞) |>.mul (cP a)
    have h0 : OmU (some a) (some a) = 0 := by fin_cases a <;> simp [OmU, OmegaM]
    rw [e, pd_addU t1 (t2.add t3) a hx, pd_addU t2 t3 a hx, pd_cmulU cZ _ a hx, pd_cmulU cQ _ a hx,
      pd_cmulU (cP a) _ a hx, pd_Qf R a hx, pd_mul_at (hs _ x) (hs _ x), pd_prp, pd_prp, h0]
    simp
  have h2 : ∑ a : Dir, (OmU (some i) (some a) : ℂ) * prp (some a) x = ∑ a : Dir, Om2 (some i) (some a) * (x a : ℂ) := by
    unfold prp Om2
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_option]
    simp [OmU, mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2]
  have h3 : ∑ a, dO (some i) (some a) * pd a (Zf R) x = pd i (Zf R) x := by simp [dO]
  rw [h3]
  have h4 : ∑ a : Dir, Om2 (some i) (some a) * ((x a : ℂ) * (vs R x / 2 - 1 / 12)) =
      (vs R x / 2 - 1 / 12) * ∑ a : Dir, Om2 (some i) (some a) * (x a : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [h4]; ring

lemma Om2_vec (i : Dir) (x : Dir → ℝ) : ∑ a : Dir, Om2 (some i) (some a) * (x a : ℂ) =
    (x 1 : ℂ) * (OmU (some i) (some 0) : ℂ) - (x 0 : ℂ) * (OmU (some i) (some 1) : ℂ) := by
  unfold Om2
  simp only [Fintype.sum_option, Fin.sum_univ_four]
  fin_cases i <;> simp [OmU, OmegaM]

/-- **`G̊D = DS̊`** at order two. -/
lemma Ld_EX (μ : ℂ) (R : ℝ) (o o'' : Option Dir) (α β : LieIdx N) {d x : Dir → ℝ} (hx : x ∈ Uo) (h0 : x 0 = d 0)
    (h1 : x 1 = d 1) : LdR X μ (EXF X R) o o'' α β d x - LdL X μ (EXF X R) o o'' α β d x = 0 := by
  have hz1 : ∀ n i δ β y, EXF X R n none (some i) δ β y = 0 := fun n i δ β y => congrFun (EXF_off X R n i δ β).1 y
  have hz2 : ∀ n i δ β y, EXF X R n (some i) none δ β y = 0 := fun n i δ β y => congrFun (EXF_off X R n i δ β).2 y
  have hp1 : ∀ n i δ β a y, pd a (EXF X R n none (some i) δ β) y = 0 := fun n i δ β a y => by
    rw [(EXF_off X R n i δ β).1]; exact pd_zero' a y
  rcases o'' with _ | j
  · rcases o with _ | i
    · rw [LdR_none, LdL_none]; simp [hz1, hp1]
    · rw [LdR_none, LdL_some]
      have hn : ∀ γ, EXF X R 1 none none γ β x = 0 := fun γ => by simp [EXF, EX, OmU]
      have hv : ∀ (j : Dir) γ, EXF X R 1 (some i) (some j) γ β x =
        -(c4 * vs R x * (OmU (some i) (some j) : ℂ) * ((adMat X γ β : ℝ) : ℂ)) := fun _ _ => rfl
      have e1 : ∀ a : Dir, pd a (EXF X R 2 (some i) (some a) α β) x = c4 * A2 X α β * pd a (W2 R (some i) (some a)) x :=
        fun a => pd_cmulU (isCl_W2 R _ _).1 _ a hx
      have e2 : pd i (EXF X R 2 none none α β) x = c4 * A2 X α β * pd i (Zf R) x := by
        have : EXF X R 2 none none α β = fun y => c4 * A2 X α β * Zf R y := by
          funext y; simp [EXF, EX, W2, dO, Om2, prp, OmU]
        rw [this]; exact pd_cmulU (isCl_Zf R).1 _ i hx
      have e3 : ∑ γ, ((adMat X α γ : ℝ) : ℂ) * ((1 / 2) * μ * ((d 1 : ℂ) * EXF X R 1 (some i) (some 0) γ β x -
          (d 0 : ℂ) * EXF X R 1 (some i) (some 1) γ β x)) = -((1 / 2) * μ * c4 * vs R x * A2 X α β *
            ((d 1 : ℂ) * (OmU (some i) (some 0) : ℂ) - (d 0 : ℂ) * (OmU (some i) (some 1) : ℂ))) := by
        rw [A2, Matrix.mul_apply, ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [hv, hv]; push_cast; ring
      rw [e3, e2, Finset.sum_congr rfl fun a _ => e1 a, ← Finset.mul_sum, div_W2 R i hx, Om2_vec, h0, h1]
      simp only [hn, mul_zero, Finset.sum_const_zero]
      ring
  · rw [LdR_some]
    rcases o with _ | i
    · rw [LdL_none, sub_zero]
    · rw [LdL_some]; simp [hz1, hp1]

end YMFlow.M3.Proofs.Kernels
