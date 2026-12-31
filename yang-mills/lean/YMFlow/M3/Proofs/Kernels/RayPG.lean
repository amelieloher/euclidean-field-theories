module

public import YMFlow.M3.Proofs.Kernels.RayW

/-!
# l.kernels, helper: `p ⊛ g → 0` along the rays

`Gs R = Kf + PL R` is on the cosets `EX R + F`. The terms of `HH p (Gs R)` tend to `0` along `d + ne_2` except
`-ΔEX₂ + BU·EX₁`, which is explicit and tends to `0`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The frame coefficients of the kernels for the scale `R`. -/
def Gs (χ : ℝ → ℝ) (X : Lie N) (p : ℕ → Us → Us → LieEnd N) (h : EntF N) (R : ℝ) : EntF N := fun n o o' δ β d =>
  Kf χ X p h n o o' δ β d + PL X R n (o, δ) (o', β) d

/-- `EX R + F`. -/
def VV (X : Lie N) (F : EntF N) (R : ℝ) : EntF N := fun n o o' δ β d => EX X R n (o, δ) (o', β) d + F n o o' δ β d

variable {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N}

lemma Corr.Gs_eq (C : Corr χ X p F h) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (o o' : Option Dir) (δ β : LieIdx N) {d : Dir → ℝ}
    (hd : d ∈ cosU o o') : Gs χ X p h R n o o' δ β d = VV X F R n o o' δ β d := by
  rw [Gs, VV, C.Kf_eq hn o o' δ β hd, EX_eq X R hn]; ring

lemma Corr.isExt (C : Corr χ X p F h) (R : ℝ) : IsExt χ X p (Gs χ X p h R) := fun n hn o o' δ β =>
  ⟨fun d => PL X R n (o, δ) (o', β) d - h n o o' δ β d, (isPoly_PL X R n _ _).sub (C.adm n hn _ _ _ _).1, fun d _ => by
    rw [Gs, Kf]; ring⟩

lemma Corr.isCl_VV (C : Corr χ X p F h) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (o o' : Option Dir) (δ β : LieIdx N) :
    IsCl (2 * n - 2) 1 (VV X F R n o o' δ β) :=
  (isCl_EX X R hn _ _).add ((C.cl n hn o o' δ β).mono (by linarith) le_rfl)

/-- The displacements are half-integer vectors. -/
lemma cosU_dich {o o' : Option Dir} {x : Dir → ℝ} (hx : x ∈ cosU o o') : x = 0 ∨ 1 / 2 ≤ ‖x‖ := by
  obtain ⟨z, rfl⟩ := hx
  have hm : ∀ o : Option Dir, ∀ a, ∃ m : ℤ, offU o a = m / 2 := fun o a => by
    rcases o with _ | i
    · exact ⟨0, by simp [offU]⟩
    · by_cases h : a = i
      · subst h; exact ⟨1, by simp [offU]⟩
      · exact ⟨0, by simp [offU, h]⟩
  have hint : ∀ a, ∃ m : ℤ, uU o o' z a = m / 2 := fun a => by
    obtain ⟨m, hm1⟩ := hm o a
    obtain ⟨m', hm2⟩ := hm o' a
    refine ⟨2 * z a + m - m', ?_⟩
    show ptR z a + offU o a - offU o' a = _
    rw [hm1, hm2, ptR]; push_cast; ring
  by_cases h0 : uU o o' z = 0
  · exact Or.inl h0
  · right
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h0
    obtain ⟨m, hm⟩ := hint a
    have hm0 : m ≠ 0 := fun h => ha (by rw [hm, h]; simp)
    have h1 := norm_le_pi_norm (uU o o' z) a
    rw [hm, Real.norm_eq_abs, abs_div, abs_two] at h1
    have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    linarith

lemma rayOK {o o' : Option Dir} {d : Dir → ℝ} (hd : d ∈ cosU o o') (τ' : Option Dir) : RayOK (uU o τ') d := fun n y => by
  have h1 := coset_sub padL padL padL τ' (rayD_mem (latInv_coset padL padL o o') hd n) y
  rcases cosU_dich h1 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- One term of the convolution. -/
def TT (X : Lie N) (p : ℕ → Us → Us → LieEnd N) (V : EntF N) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ)
    (e a b : ℕ) (n : ℕ) : ℂ :=
  ∑ γ, ∑ δ, ∑ τ', (((adMat X ^ e) α γ : ℝ) : ℂ) * Inn (cKer padL padL (p a) o τ' γ δ) (uU o τ') (V b τ' o'' δ β) e d n

lemma HH_ray {G V : EntF N} (hGV : ∀ n ≤ 2, ∀ o o' δ β, ∀ d ∈ cosU o o', G n o o' δ β d = V n o o' δ β d)
    {m : ℕ} (hm : m ≤ 2) (o o'' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o'') (n : ℕ) :
    HH X padL padL p G m o o'' α β (rayD d n) =
      ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), TT X p V o o'' α β d e a (m - e - a) n := by
  unfold HH TT
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun τ' _ => ?_
  congr 1
  refine tsum_congr fun y => ?_
  rw [hGV _ (by omega) _ _ _ _ _ (coset_sub padL padL padL τ' (rayD_mem (latInv_coset padL padL o o'') hd n) y)]

/-- The limit of one term from the limits of the sums. -/
lemma TT_tendsto {V : EntF N} {o o'' : Option Dir} {α β : LieIdx N} {d : Dir → ℝ} {e a b : ℕ}
    (L : LieIdx N → LieIdx N → Option Dir → ℕ → ℂ)
    (hL : ∀ γ δ τ', Tendsto (fun n => Inn (cKer padL padL (p a) o τ' γ δ) (uU o τ') (V b τ' o'' δ β) e d n - L γ δ τ' n)
      atTop (𝓝 0)) :
    Tendsto (fun n => TT X p V o o'' α β d e a b n - ∑ γ, ∑ δ, ∑ τ', (((adMat X ^ e) α γ : ℝ) : ℂ) * L γ δ τ' n)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum (s := Finset.univ) fun γ _ => tendsto_finsetSum (s := Finset.univ) fun δ _ =>
    tendsto_finsetSum (s := Finset.univ) fun τ' _ => (hL γ δ τ').const_mul (((adMat X ^ e) α γ : ℝ) : ℂ)
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr fun n => ?_
  unfold TT
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma TT_zero {V : EntF N} {o o'' : Option Dir} {α β : LieIdx N} {d : Dir → ℝ} {e a b : ℕ}
    (hL : ∀ γ δ τ', Tendsto (Inn (cKer padL padL (p a) o τ' γ δ) (uU o τ') (V b τ' o'' δ β) e d) atTop (𝓝 0)) :
    Tendsto (TT X p V o o'' α β d e a b) atTop (𝓝 0) := by
  have h := TT_tendsto (X := X) (α := α) (L := fun _ _ _ _ => 0) (fun γ δ τ' => by simpa using hL γ δ τ')
  simpa using h

lemma sum_Aone (G : LieIdx N → ℂ) (X : Lie N) (α : LieIdx N) : ∑ γ, (((adMat X ^ 0) α γ : ℝ) : ℂ) * G γ = G α := by
  rw [pow_zero, Finset.sum_eq_single α]
  · simp
  · intro γ _ h; simp [Matrix.one_apply_ne h.symm]
  · simp

/-! ## The hypotheses at order zero and one in terms of moments -/

lemma p0_moments (hp : NearP X p) (hm : ∀ n, MomK padL padL (p n)) (o τ' : Option Dir) (γ δ : LieIdx N) :
    ∑' y, cKer padL padL (p 0) o τ' γ δ y = 0 ∧ (∀ a, ∑' y, cKer padL padL (p 0) o τ' γ δ y * (uU o τ' y a : ℂ) = 0) ∧
      ∀ a b, ∑' y, cKer padL padL (p 0) o τ' γ δ y * (uU o τ' y a : ℂ) * (uU o τ' y b : ℂ) =
        if a = b then -2 * (1 : Matrix (Ui N) (Ui N) ℂ) (o, γ) (τ', δ) else 0 := by
  refine moments_sq (hm 0 o τ' γ δ) ?_
  exact (hp.d0.entry (o, γ) (τ', δ)).congr fun k _ => rfl

lemma p1_moment (hp : NearP X p) (hm : ∀ n, MomK padL padL (p n)) (o τ' : Option Dir) (γ δ : LieIdx N) :
    ∑' y, cKer padL padL (p 1) o τ' γ δ y = BU X (o, γ) (τ', δ) := by
  refine moment_const (hm 1 o τ' γ δ) ?_
  exact (hp.d1.entry (o, γ) (τ', δ)).congr fun k _ => rfl

/-! ## The leading terms of order two -/

/-- `-ΔEX₂ + BU·EX₁ → 0` along the rays. -/
lemma lead_zero (X : Lie N) (R : ℝ) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ) :
    Tendsto (fun n => -lap (EX X R 2 (o, α) (o'', β)) (rayD d n) +
      ∑ δ, ∑ τ', BU X (o, α) (τ', δ) * EX X R 1 (τ', δ) (o'', β) (rayD d n)) atTop (𝓝 0) := by
  have h1 : ∀ x, ∑ δ, ∑ τ', BU X (o, α) (τ', δ) * EX X R 1 (τ', δ) (o'', β) x =
      2 * c4 * A2 X α β * (vs R x * Om2 o o'') := fun x => by
    rw [A2, Matrix.mul_apply, Om2, ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    simp only [EX, BU, Matrix.of_apply]
    push_cast; ring
  have h2 : Tendsto (fun n => c4 * A2 X α β * dO o o'' * (2 * ((d 0 : ℂ) * d 0 + (d 1 : ℂ) * d 1)) / 8 *
      rad 1 (rayD d n)) atTop (𝓝 0) := by
    have := (ray0 (s := -2) (by norm_num) (isCl_rad1.mono le_rfl (Nat.zero_le 1)) d).const_mul
      (c4 * A2 X α β * dO o o'' * (2 * ((d 0 : ℂ) * d 0 + (d 1 : ℂ) * d 1)) / 8)
    simpa using this
  refine h2.congr' ?_
  filter_upwards [(tendsto_norm_rayD d).eventually_ge_atTop (1 / 4)] with n hn
  have hU := mem_Uo hn
  rw [h1]
  have e : EX X R 2 (o, α) (o'', β) = fun x => c4 * A2 X α β * W2 R o o'' x := rfl
  rw [e, lap_cmul (isCl_W2 R o o'').1 _ hU, lap_W2 R o o'' hU]
  have h3 := rad_mulU 0 hU
  have h0 : rad 0 (rayD d n) = 1 := by simp [rad]
  rw [h0] at h3
  have h4 : qfC (rayD d n) = 2 * ((d 0 : ℂ) * d 0 + (d 1 : ℂ) * d 1) - esqC (rayD d n) := by
    unfold qfC rayD
    simp only [Function.update_of_ne (show (0 : Dir) ≠ 2 by decide), Function.update_of_ne (show (1 : Dir) ≠ 2 by decide)]
    ring
  rw [h4, ← h3]; ring

/-- The terms of order two with a limit: `p₀*V₂`. -/
lemma TT_002 (C : Corr χ X p F h) (hp : NearP X p) (hm : ∀ n, MomK padL padL (p n)) (R : ℝ) (o o'' : Option Dir)
    (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o'') :
    Tendsto (fun n => TT X p (VV X F R) o o'' α β d 0 0 2 n + lap (VV X F R 2 o o'' α β) (rayD d n)) atTop (𝓝 0) := by
  have h := TT_tendsto (X := X) (p := p) (V := VV X F R) (o := o) (o'' := o'') (α := α) (β := β) (d := d) (e := 0) (a := 0)
    (b := 2) (L := fun γ δ τ' n => -((1 : Matrix (Ui N) (Ui N) ℂ) (o, γ) (τ', δ) * lap (VV X F R 2 τ' o'' δ β) (rayD d n)))
    fun γ δ τ' => by
      refine (inn_TS (by norm_num) (C.isCl_VV R le_rfl τ' o'' δ β) (hm 0 o τ' γ δ) (rayOK hd τ') 0).congr fun n => ?_
      obtain ⟨m0, m1, m2⟩ := p0_moments hp hm o τ' γ δ
      rw [cw_zero, TS, m0]
      simp only [m1, m2, zero_mul, Finset.sum_const_zero, sub_zero, zero_add, ite_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, lap, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
  refine h.congr fun n => ?_
  have e : ∑ γ, ∑ δ, ∑ τ', (((adMat X ^ 0) α γ : ℝ) : ℂ) *
      -((1 : Matrix (Ui N) (Ui N) ℂ) (o, γ) (τ', δ) * lap (VV X F R 2 τ' o'' δ β) (rayD d n)) =
      -lap (VV X F R 2 o o'' α β) (rayD d n) := by
    simp only [← Finset.mul_sum]
    rw [sum_Aone (fun γ => ∑ δ, ∑ τ', -((1 : Matrix (Ui N) (Ui N) ℂ) (o, γ) (τ', δ) *
      lap (VV X F R 2 τ' o'' δ β) (rayD d n))) X α, Finset.sum_eq_single α, Finset.sum_eq_single o]
    · simp
    · intro τ' _ h; rw [Matrix.one_apply_ne (fun h' => h (congrArg Prod.fst h').symm)]; simp
    · simp
    · intro δ _ h
      refine Finset.sum_eq_zero fun τ' _ => ?_
      rw [Matrix.one_apply_ne (fun h' => h (congrArg Prod.snd h').symm)]; simp
    · simp
  rw [e, sub_neg_eq_add]

/-- The terms of order two with a limit: `p₁*V₁`. -/
lemma TT_011 (C : Corr χ X p F h) (hp : NearP X p) (hm : ∀ n, MomK padL padL (p n)) (R : ℝ) (o o'' : Option Dir)
    (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o'') :
    Tendsto (fun n => TT X p (VV X F R) o o'' α β d 0 1 1 n -
      ∑ δ, ∑ τ', BU X (o, α) (τ', δ) * VV X F R 1 τ' o'' δ β (rayD d n)) atTop (𝓝 0) := by
  have h := TT_tendsto (X := X) (p := p) (V := VV X F R) (o := o) (o'' := o'') (α := α) (β := β) (d := d) (e := 0) (a := 1)
    (b := 1) (L := fun γ δ τ' n => BU X (o, γ) (τ', δ) * VV X F R 1 τ' o'' δ β (rayD d n))
    fun γ δ τ' => by
      refine (inn_lead (by norm_num) (C.isCl_VV R one_le_two τ' o'' δ β) (hm 1 o τ' γ δ) (rayOK hd τ') 0).congr fun n => ?_
      rw [cw_zero, p1_moment hp hm]
  refine h.congr fun n => ?_
  simp only [← Finset.mul_sum]
  rw [sum_Aone (fun γ => ∑ δ, ∑ τ', BU X (o, γ) (τ', δ) * VV X F R 1 τ' o'' δ β (rayD d n)) X α]

/-- **`p ⊛ g → 0` along the rays.** -/
theorem PG_ray (C : Corr χ X p F h) (hp : NearP X p) (hm : ∀ n, MomK padL padL (p n)) (R : ℝ) {m : ℕ} (hm2 : m ≤ 2)
    (o o'' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o'') :
    Tendsto (fun n => HH X padL padL p (Gs χ X p h R) m o o'' α β (rayD d n)) atTop (𝓝 0) := by
  have hV0 : ∀ e a, Tendsto (TT X p (VV X F R) o o'' α β d e a 0) atTop (𝓝 0) := fun e a =>
    TT_zero fun γ δ τ' => inn_zero (by norm_num) (C.isCl_VV R (Nat.zero_le 2) τ' o'' δ β) (hm a o τ' γ δ) (rayOK hd τ') e
  have hV1 : ∀ e ≤ 1, Tendsto (TT X p (VV X F R) o o'' α β d e 0 1) atTop (𝓝 0) := fun e he =>
    TT_zero fun γ δ τ' => inn_one (by norm_num) (C.isCl_VV R one_le_two τ' o'' δ β) (hm 0 o τ' γ δ) (rayOK hd τ') e (by
      obtain ⟨m0, m1, -⟩ := p0_moments hp hm o τ' γ δ
      interval_cases e
      · rw [cw_zero, m0]
      · rw [tsum_cw_one (hm 0 o τ' γ δ), m1, m1]; simp)
  simp only [HH_ray (X := X) (p := p) (fun n hn o o' δ β d hd => C.Gs_eq R hn o o' δ β hd) hm2 o o'' α β hd]
  interval_cases m
  · simpa using hV0 0 0
  · have := ((hV1 0 (by norm_num)).add (hV0 0 1)).add (hV0 1 0)
    simpa [Finset.sum_range_succ] using this
  · have hF : Tendsto (fun n => -lap (F 2 o o'' α β) (rayD d n) +
        ∑ δ, ∑ τ', BU X (o, α) (τ', δ) * F 1 τ' o'' δ β (rayD d n)) atTop (𝓝 0) := by
      have f1 := tendsto_finsetSum (s := Finset.univ) fun b _ =>
        ray0 (by norm_num) (isCl_pd (isCl_pd (C.cl 2 le_rfl o o'' α β) b) b) d
      have f2 := tendsto_finsetSum (s := Finset.univ) fun δ _ => tendsto_finsetSum (s := Finset.univ) fun τ' _ =>
        (ray0 (by norm_num) (C.cl 1 one_le_two τ' o'' δ β) d).const_mul (BU X (o, α) (τ', δ))
      have := f1.neg.add f2
      simpa [lap] using this
    have hlead := (lead_zero X R o o'' α β d).add hF
    have hsum := ((((((TT_002 C hp hm R o o'' α β hd).add (TT_011 C hp hm R o o'' α β hd)).add hlead).add
      (hV0 0 2)).add (hV1 1 le_rfl)).add (hV0 1 1)).add (hV0 2 0)
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [(tendsto_norm_rayD d).eventually_ge_atTop (1 / 4)] with n hn
    have hl : lap (VV X F R 2 o o'' α β) (rayD d n) =
        lap (EX X R 2 (o, α) (o'', β)) (rayD d n) + lap (F 2 o o'' α β) (rayD d n) :=
      lap_add (isCl_EX X R le_rfl _ _).1 (C.cl 2 le_rfl o o'' α β).1 (mem_Uo hn)
    have hv : ∀ δ τ', VV X F R 1 τ' o'' δ β (rayD d n) =
      EX X R 1 (τ', δ) (o'', β) (rayD d n) + F 1 τ' o'' δ β (rayD d n) := fun _ _ => rfl
    rw [hl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hv, mul_add, Finset.sum_add_distrib]
    norm_num
    ring

end YMFlow.M3.Proofs.Kernels
