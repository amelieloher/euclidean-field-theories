module

public import YMFlow.M3.Proofs.Kernels.RayGV

/-!
# l.kernels, helper: the exact identities on the cosets

The polynomials of `PG_poly` and `GV_poly` tend to `0` along the rays, hence vanish: `p ⊛ g = δ` and `g ⊛ v = v ⊛ g`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ} {X : Lie N} {p v : ℕ → Us → Us → LieEnd N} {F h : EntF N} {μ : ℂ}

/-- **`p ⊛ g = δ`.** -/
theorem PG_exact (hχ : IsCutoff χ) (C : Corr χ X p F h) (hp : NearP X p) (hm : ∀ n, MomK padL padL (p n)) (R : ℝ) {m : ℕ}
    (hm2 : m ≤ 2) (o o'' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o'') :
    HH X padL padL p (Gs χ X p h R) m o o'' α β d = if m = 0 ∧ o = o'' ∧ α = β ∧ d = 0 then 1 else 0 := by
  obtain ⟨-, g, hg, e⟩ := PG_poly hχ X hm hp.sd (C.isExt R) hm2 o o'' α β
  have hL := latInv_coset padL padL o o''
  have hz := hg.eq_zero_of_ray hL fun d hd => by
    refine (PG_ray C hp hm R hm2 o o'' α β hd).congr' ?_
    filter_upwards [(tendsto_norm_rayD d).eventually_ge_atTop (1 / 4)] with n hn
    have h0 : rayD d n ≠ 0 := fun h => by rw [h, norm_zero] at hn; norm_num at hn
    rw [e _ (rayD_mem hL hd n), if_neg (fun h => h0 h.2.2.2), zero_add]
  rw [e d hd, hz, add_zero]

section GV

lemma TT_hi {V : EntF N} {a : ℕ} (ha : v a = 0) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ) (e b n : ℕ) :
    TT X v V o o'' α β d e a b n = 0 := by
  unfold TT; simp [Inn_hi ha]

lemma TR_hi {V : EntF N} {b : ℕ} (hb : v b = 0) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ) (e a n : ℕ) :
    TR X v V o o'' α β d e a b n = 0 := by
  unfold TR; simp [Inn_hi hb]

lemma tendsto_LdR (C : Corr χ X p F h) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ) :
    Tendsto (fun n => LdR X μ F o o'' α β d (rayD d n)) atTop (𝓝 0) := by
  have h1 := tendsto_finsetSum (s := Finset.univ) fun γ _ => tendsto_finsetSum (s := Finset.univ) fun δ _ =>
    tendsto_finsetSum (s := Finset.univ) fun τ' _ => (((tendsto_finsetSum (s := Finset.univ) fun a _ =>
      (ray0 (by norm_num) (isCl_pd (C.cl 2 le_rfl o τ' γ δ) a) d).const_mul (MM μ a τ' o'' δ β)).neg).const_mul
        ((-1 : ℂ) ^ 0)).const_mul (((adMat X ^ 0) α γ : ℝ) : ℂ)
  have h2 := tendsto_finsetSum (s := Finset.univ) fun γ _ => tendsto_finsetSum (s := Finset.univ) fun δ _ =>
    tendsto_finsetSum (s := Finset.univ) fun τ' _ => ((((ray0 (by norm_num) (C.cl 1 one_le_two o τ' γ δ) d).const_mul
      ((1 / 2) * (MM μ 0 τ' o'' δ β * (d 1 : ℂ) - MM μ 1 τ' o'' δ β * (d 0 : ℂ)))).const_mul
        ((-1 : ℂ) ^ 1))).const_mul (((adMat X ^ 1) α γ : ℝ) : ℂ)
  have := h1.add h2
  simp only [mul_zero, Finset.sum_const_zero, neg_zero, add_zero] at this
  exact this

lemma tendsto_LdL (C : Corr χ X p F h) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ) :
    Tendsto (fun n => LdL X μ F o o'' α β d (rayD d n)) atTop (𝓝 0) := by
  have h1 := tendsto_finsetSum (s := Finset.univ) fun γ _ => tendsto_finsetSum (s := Finset.univ) fun δ _ =>
    tendsto_finsetSum (s := Finset.univ) fun τ' _ => ((tendsto_finsetSum (s := Finset.univ) fun a _ =>
      (ray0 (by norm_num) (isCl_pd (C.cl 2 le_rfl τ' o'' δ β) a) d).const_mul (MM μ a o τ' γ δ)).neg).const_mul
        (((adMat X ^ 0) α γ : ℝ) : ℂ)
  have h2 := tendsto_finsetSum (s := Finset.univ) fun γ _ => tendsto_finsetSum (s := Finset.univ) fun δ _ =>
    tendsto_finsetSum (s := Finset.univ) fun τ' _ => ((ray0 (by norm_num) (C.cl 1 one_le_two τ' o'' δ β) d).const_mul
      ((1 / 2) * (MM μ 0 o τ' γ δ * (d 1 : ℂ) - MM μ 1 o τ' γ δ * (d 0 : ℂ)))).const_mul (((adMat X ^ 1) α γ : ℝ) : ℂ)
  have := h1.add h2
  simp only [mul_zero, Finset.sum_const_zero, neg_zero, add_zero] at this
  exact this

lemma VV_pd (C : Corr χ X p F h) (R : ℝ) (o o' : Option Dir) (δ β : LieIdx N) (a : Dir) {x : Dir → ℝ} (hx : x ∈ Uo) :
    pd a (VV X F R 2 o o' δ β) x = pd a (EXF X R 2 o o' δ β) x + pd a (F 2 o o' δ β) x :=
  pd_addU (isCl_EX X R le_rfl _ _).1 (C.cl 2 le_rfl o o' δ β).1 a hx

lemma LdR_add (C : Corr χ X p F h) (R : ℝ) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ) {x : Dir → ℝ}
    (hx : x ∈ Uo) : LdR X μ (VV X F R) o o'' α β d x = LdR X μ (EXF X R) o o'' α β d x + LdR X μ F o o'' α β d x := by
  have hv : ∀ τ' γ δ, VV X F R 1 o τ' γ δ x = EXF X R 1 o τ' γ δ x + F 1 o τ' γ δ x := fun _ _ _ => rfl
  unfold LdR
  simp only [VV_pd C R _ _ _ _ _ hx, hv, mul_add, Finset.sum_add_distrib, neg_add]
  ring

lemma LdL_add (C : Corr χ X p F h) (R : ℝ) (o o'' : Option Dir) (α β : LieIdx N) (d : Dir → ℝ) {x : Dir → ℝ}
    (hx : x ∈ Uo) : LdL X μ (VV X F R) o o'' α β d x = LdL X μ (EXF X R) o o'' α β d x + LdL X μ F o o'' α β d x := by
  have hv : ∀ τ' δ, VV X F R 1 τ' o'' δ β x = EXF X R 1 τ' o'' δ β x + F 1 τ' o'' δ β x := fun _ _ => rfl
  unfold LdL
  simp only [VV_pd C R _ _ _ _ _ hx, hv, mul_add, Finset.sum_add_distrib, neg_add]
  ring

/-- The limit of the mirror terms of order two. -/
lemma TR_two (C : Corr χ X p F h) (hv : VData v μ) (R : ℝ) (o o'' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ}
    (hd : d ∈ cosU o o'') : Tendsto (fun n => TR X v (VV X F R) o o'' α β d 0 2 0 n +
      TR X v (VV X F R) o o'' α β d 1 1 0 n - LdR X μ (VV X F R) o o'' α β d (rayD d n)) atTop (𝓝 0) := by
  have h1 := TR_tendsto (X := X) (v := v) (V := VV X F R) (o := o) (o'' := o'') (α := α) (β := β) (d := d) (e := 0)
    (a := 2) (b := 0) (L := fun γ δ τ' n => -∑ a, MM μ a τ' o'' δ β * pd a (VV X F R 2 o τ' γ δ) (rayD d n))
    fun γ δ τ' => by
      refine (inn_TS (by norm_num) (C.isCl_VV R le_rfl o τ' γ δ) (hv.mom 0 τ' o'' δ β) (rayOK' hd τ') 0).congr fun n => ?_
      rw [cw_zero, TS, hv.m0]
      simp only [hv.m1, hv.m2, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub, add_zero]
  have h2 := TR_tendsto (X := X) (v := v) (V := VV X F R) (o := o) (o'' := o'') (α := α) (β := β) (d := d) (e := 1)
    (a := 1) (b := 0) (L := fun γ δ τ' n => (1 / 2) * (MM μ 0 τ' o'' δ β * (d 1 : ℂ) - MM μ 1 τ' o'' δ β * (d 0 : ℂ)) *
      VV X F R 1 o τ' γ δ (rayD d n))
    fun γ δ τ' => by
      refine (inn_lead (by norm_num) (C.isCl_VV R one_le_two o τ' γ δ) (hv.mom 0 τ' o'' δ β) (rayOK' hd τ') 1).congr
        fun n => ?_
      rw [tsum_cw_one (hv.mom 0 τ' o'' δ β), hv.m1, hv.m1]
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  unfold LdR; ring

/-- The limit of the terms of order two of `v ⊛ g`. -/
lemma TL_two (C : Corr χ X p F h) (hv : VData v μ) (R : ℝ) (o o'' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ}
    (hd : d ∈ cosU o o'') : Tendsto (fun n => TT X v (VV X F R) o o'' α β d 0 0 2 n +
      TT X v (VV X F R) o o'' α β d 1 0 1 n - LdL X μ (VV X F R) o o'' α β d (rayD d n)) atTop (𝓝 0) := by
  have h1 := TT_tendsto (X := X) (p := v) (V := VV X F R) (o := o) (o'' := o'') (α := α) (β := β) (d := d) (e := 0)
    (a := 0) (b := 2) (L := fun γ δ τ' n => -∑ a, MM μ a o τ' γ δ * pd a (VV X F R 2 τ' o'' δ β) (rayD d n))
    fun γ δ τ' => by
      refine (inn_TS (by norm_num) (C.isCl_VV R le_rfl τ' o'' δ β) (hv.mom 0 o τ' γ δ) (rayOK hd τ') 0).congr fun n => ?_
      rw [cw_zero, TS, hv.m0]
      simp only [hv.m1, hv.m2, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub, add_zero]
  have h2 := TT_tendsto (X := X) (p := v) (V := VV X F R) (o := o) (o'' := o'') (α := α) (β := β) (d := d) (e := 1)
    (a := 0) (b := 1) (L := fun γ δ τ' n => (1 / 2) * (MM μ 0 o τ' γ δ * (d 1 : ℂ) - MM μ 1 o τ' γ δ * (d 0 : ℂ)) *
      VV X F R 1 τ' o'' δ β (rayD d n))
    fun γ δ τ' => by
      refine (inn_lead (by norm_num) (C.isCl_VV R one_le_two τ' o'' δ β) (hv.mom 0 o τ' γ δ) (rayOK hd τ') 1).congr
        fun n => ?_
      rw [tsum_cw_one (hv.mom 0 o τ' γ δ), hv.m1, hv.m1]
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  unfold LdL; ring

/-- **`g ⊛ v - v ⊛ g → 0` along the rays.** -/
theorem GV_ray (C : Corr χ X p F h) (hv : VData v μ) (R : ℝ) {m : ℕ} (hm2 : m ≤ 2)
    (o o'' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o'') :
    Tendsto (fun n => HHR X v (Gs χ X p h R) m o o'' α β (rayD d n) -
      HH X padL padL v (Gs χ X p h R) m o o'' α β (rayD d n)) atTop (𝓝 0) := by
  have hL0 : ∀ e, Tendsto (TT X v (VV X F R) o o'' α β d e 0 0) atTop (𝓝 0) := fun e =>
    TT_zero fun γ δ τ' => inn_zero (by norm_num) (C.isCl_VV R (Nat.zero_le 2) τ' o'' δ β) (hv.mom 0 o τ' γ δ)
      (rayOK hd τ') e
  have hR0 : ∀ e, Tendsto (TR X v (VV X F R) o o'' α β d e 0 0) atTop (𝓝 0) := fun e =>
    TR_zero fun γ δ τ' => inn_zero (by norm_num) (C.isCl_VV R (Nat.zero_le 2) o τ' γ δ) (hv.mom 0 τ' o'' δ β)
      (rayOK' hd τ') e
  have hL1 : Tendsto (TT X v (VV X F R) o o'' α β d 0 0 1) atTop (𝓝 0) :=
    TT_zero fun γ δ τ' => inn_one (by norm_num) (C.isCl_VV R one_le_two τ' o'' δ β) (hv.mom 0 o τ' γ δ)
      (rayOK hd τ') 0 (by rw [cw_zero, hv.m0])
  have hR1 : Tendsto (TR X v (VV X F R) o o'' α β d 0 1 0) atTop (𝓝 0) :=
    TR_zero fun γ δ τ' => inn_one (by norm_num) (C.isCl_VV R one_le_two o τ' γ δ) (hv.mom 0 τ' o'' δ β)
      (rayOK' hd τ') 0 (by rw [cw_zero, hv.m0])
  have hG : ∀ n ≤ 2, ∀ o o' δ β, ∀ d ∈ cosU o o', Gs χ X p h R n o o' δ β d = VV X F R n o o' δ β d :=
    fun n hn o o' δ β d hd => C.Gs_eq R hn o o' δ β hd
  simp only [HH_ray (X := X) (p := v) hG hm2 o o'' α β hd, HHR_ray (X := X) hv.tik hG hm2 o o'' α β hd]
  have t1 := fun e b n => TT_hi (X := X) (V := VV X F R) (hv.hi 1 le_rfl) o o'' α β d e b n
  have t2 := fun e b n => TT_hi (X := X) (V := VV X F R) (hv.hi 2 (by norm_num)) o o'' α β d e b n
  have r1 := fun e b n => TR_hi (X := X) (V := VV X F R) (hv.hi 1 le_rfl) o o'' α β d e b n
  have r2 := fun e b n => TR_hi (X := X) (V := VV X F R) (hv.hi 2 (by norm_num)) o o'' α β d e b n
  interval_cases m
  · simpa using (hR0 0).sub (hL0 0)
  · have := (hR1.add (hR0 1)).sub (hL1.add (hL0 1))
    simpa [Finset.sum_range_succ, t1, r1] using this
  · have hF := (tendsto_LdR (μ := μ) C o o'' α β d).sub (tendsto_LdL (μ := μ) C o o'' α β d)
    have hsum := (((TR_two C hv R o o'' α β hd).add (hR0 2)).sub ((TL_two C hv R o o'' α β hd).add (hL0 2))).add hF
    simp only [add_zero, sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [(tendsto_norm_rayD d).eventually_ge_atTop (1 / 4)] with n hn
    have hU := mem_Uo hn
    have hE := Ld_EX (X := X) μ R o o'' α β (d := d) hU (by simp [rayD]) (by simp [rayD])
    rw [LdR_add C R o o'' α β d hU, LdL_add C R o o'' α β d hU]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
    simp only [t1, t2, r1, r2]
    linear_combination -hE

/-- **`g ⊛ v = v ⊛ g`.** -/
theorem GV_exact (hχ : IsCutoff χ) (C : Corr χ X p F h) (hp : NearP X p) (hm : ∀ n, MomK padL padL (p n))
    (hv : VData v μ) (hA : ∀ n, ComO (AmU X) (symF p n)) (hAv : ∀ n, ComO (AmU X) (symF v n))
    (hpv : ∀ n, EqOn (stp (AmU X) (symF p) (symF v) n) (stp (AmU X) (symF v) (symF p) n) Om) (R : ℝ) {m : ℕ}
    (hm2 : m ≤ 2) (o o'' : Option Dir) (α β : LieIdx N) {d : Dir → ℝ} (hd : d ∈ cosU o o'') :
    HHR X v (Gs χ X p h R) m o o'' α β d = HH X padL padL v (Gs χ X p h R) m o o'' α β d := by
  obtain ⟨-, -, g, hg, e⟩ := GV_poly hχ X hm hp.sd hv.tik hv.mom hA hAv hpv (C.isExt R) hm2 o o'' α β
  have hL := latInv_coset padL padL o o''
  have hz := hg.eq_zero_of_ray hL fun d hd =>
    (GV_ray C hv R hm2 o o'' α β hd).congr fun n => e _ (rayD_mem hL hd n)
  exact sub_eq_zero.mp (by rw [e d hd, hz])

end GV

end YMFlow.M3.Proofs.Kernels
