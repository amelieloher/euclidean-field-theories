module

public import YMFlow.M3.Proofs.Kernels.PStr

/-!
# l.kernels, helper: `𝒫𝒟 = 𝒟(𝒟*𝒟)` for the frame coefficients

`𝒦𝒟 = 0` (`𝒦(t)𝒟(t) = 0` near `t = 0`, l.image (ii)) gives `𝒫𝒟 = 𝒟𝒟*𝒟`; in transport frames this is
`p ⊛ v = v ⊛ p` for the magnetic convolution, hence `p̂ ⋆ v̂ = v̂ ⋆ p̂` for the symbols.
-/

@[expose] public section

noncomputable section

open Set Complex Filter Topology

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

section Gen

variable {S S' S'' : Type}

lemma convTerm_eq_zero (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    {f : ℕ → S → S' → LieEnd N} {g : ℕ → S' → S'' → LieEnd N} (m : ℕ) {s : S} {s' : S'} {s'' : S''}
    (h : ∀ a b, f a s s' * g b s' s'' = 0) : Lib.Resolvent.convTerm X dS dS' dS'' f g m s s' s'' = 0 := by
  unfold Lib.Resolvent.convTerm
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_eq_zero fun a _ => h a _, mul_zero]

/-- The terms of the convolution as Taylor coefficients of functions. -/
lemma convTerm_tcM (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    {f : ℕ → S → S' → LieEnd N} {g : ℕ → S' → S'' → LieEnd N} {m : ℕ} (hm : m ≤ 2) {s : S} {s' : S'} {s'' : S''}
    {P Q : ℝ → LieEnd N} (hP : Lib.Taylor.SmM P) (hQ : Lib.Taylor.SmM Q) (hf : ∀ n ≤ 2, f n s s' = Lib.Taylor.tcM_Scaling n P)
    (hg : ∀ n ≤ 2, g n s' s'' = Lib.Taylor.tcM_Scaling n Q) : Lib.Resolvent.convTerm X dS dS' dS'' f g m s s' s'' =
      Lib.Taylor.tcM_Scaling m fun t => Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (dS.pos s) (dS'.pos s') (dS''.pos s'') * t) * (P t * Q t) := by
  rw [Lib.Resolvent.tcM_ex_mul _ _ (hP.mul hQ) hm]
  unfold Lib.Resolvent.convTerm
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := Finset.mem_range.1 he
  congr 1
  rw [Lib.Taylor.tcM_mul_Scaling hP hQ (by omega)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.1 ha
  rw [hf a (by omega), hg _ (by omega)]

end Gen

/-- `Σ_{e' ∋ z} s(e',y)s(e',z) = lapS(y,z)`. -/
lemma sum_Sx (y z : Pt ℤ) : ∑ e' ∈ Lib.Misc.sL z, Lib.Taylor.sg e' y * Lib.Taylor.sg e' z = lapS y z := by
  rw [← lapS_comm y z, lapS]
  have hd : Disjoint (Finset.univ.image fun i : Dir => ((z, i) : Link ℤ))
      (Finset.univ.image fun i : Dir => ((z - unit i, i) : Link ℤ)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 h2
    have h3 := (Prod.mk.inj h).1
    exact Lib.Misc.unit_ne_zero j (by simpa using h3)
  rw [Lib.Misc.sL, Finset.sum_union hd, Finset.sum_image (fun i _ j _ h => (Prod.mk.inj h).2),
    Finset.sum_image (fun i _ j _ h => (Prod.mk.inj h).2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Lib.Taylor.sg (z, i) z = -1 := Lib.Laplace.sg_fst (z, i)
  have h2 : Lib.Taylor.sg (z - unit i, i) z = 1 := by
    have := Lib.Laplace.sg_tgt (z - unit i, i)
    rwa [show Link.tgt ((z - unit i, i) : Link ℤ) = z from sub_add_cancel _ _] at this
  rw [h1, h2]; ring

/-! ## The exponents -/

lemma midpt_end (f : Link ℤ) {x : Pt ℤ} (h : x = f.1 ∨ x = f.tgt) : ∃ r : ℝ, ∀ a, (x a : ℝ) - midpt f a =
    if a = f.2 then r else 0 := by
  have hm : ∀ a, midpt f a = (f.1 a : ℝ) + if a = f.2 then 1 / 2 else 0 := fun a => by
    show (f.1 a : ℝ) + ((1 / 2 : ℝ) • Pi.single f.2 1 : Dir → ℝ) a = _
    by_cases h : a = f.2
    · rw [h]; simp
    · simp [h]
  rcases h with rfl | rfl
  · exact ⟨-(1 / 2), fun a => by rw [hm]; split_ifs <;> ring⟩
  · refine ⟨1 / 2, fun a => ?_⟩
    rw [hm, Link.tgt, Pi.add_apply, Int.cast_add, Lib.Torus.unit_apply']
    split_ifs <;> ring

/-- `𝒟(t)(f,x) = s(f,x)E(kU(m_f,x)t)`. -/
lemma Dm_kU (X : Lie N) (t : ℝ) (f : Link ℤ) (x : Pt ℤ) :
    Lib.Taylor.Dm X t f x = Lib.Taylor.sg f x • Lib.SUChart.ex (adMat X) (Lib.Misc.kU (midpt f) (ptR x) * t) := by
  by_cases h : Lib.Taylor.sg f x = 0
  · rw [Lib.Taylor.Dm_sg, h, zero_smul, zero_smul]
  obtain ⟨r, hr⟩ := midpt_end f (Lib.Resolvent.sg_ne h)
  rw [Lib.Taylor.Dm_sg]
  congr 2
  have h0 := hr 0
  have h1 := hr 1
  unfold Lib.Misc.kU
  show _ = (1 / 2 : ℝ) * (midpt f 0 + (x 0 : ℝ)) * ((x 1 : ℝ) - midpt f 1) * t
  have h2 : ((x 0 : ℝ) - midpt f 0) * ((x 1 : ℝ) - midpt f 1) = 0 := by
    rw [h0, h1]
    by_cases h3 : (0 : Dir) = f.2
    · have : (1 : Dir) ≠ f.2 := by rw [← h3]; decide
      rw [if_neg this, mul_zero]
    · rw [if_neg h3, zero_mul]
  linear_combination (-(1 / 2 : ℝ) * t) * h2

/-- The area of two ends of a link and its midpoint vanishes. -/
lemma wA_ends {f : Link ℤ} {x y : Pt ℤ} (hx : Lib.Taylor.sg f x ≠ 0) (hy : Lib.Taylor.sg f y ≠ 0) :
    Lib.Resolvent.wA (ptR y) (midpt f) (ptR x) = 0 := by
  obtain ⟨r, hr⟩ := midpt_end f (Lib.Resolvent.sg_ne hx)
  obtain ⟨r', hr'⟩ := midpt_end f (Lib.Resolvent.sg_ne hy)
  rw [wA_eq]
  show (1 / 2 : ℝ) * (((y 0 : ℝ) - midpt f 0) * (midpt f 1 - (x 1 : ℝ)) -
    ((y 1 : ℝ) - midpt f 1) * (midpt f 0 - (x 0 : ℝ))) = 0
  rw [← neg_sub (x 1 : ℝ), ← neg_sub (x 0 : ℝ), hr, hr, hr', hr']
  split_ifs with h1 h2 h2
  · rw [← h1] at h2; exact absurd h2 (by decide)
  all_goals ring

lemma kU_antisymm (x y : Dir → ℝ) : Lib.Misc.kU y x = -Lib.Misc.kU x y := by unfold Lib.Misc.kU; ring

/-! ## The identity of functions of `t` -/

lemma ex_mul3 (A : LieEnd N) (a b c t : ℝ) : Lib.SUChart.ex A (a * t) * Lib.SUChart.ex A (b * t) * Lib.SUChart.ex A (c * t) = Lib.SUChart.ex A ((a + b + c) * t) := by
  rw [← Lib.SUChart.ex_add, ← Lib.SUChart.ex_add]; congr 1; ring

/-- The `𝒟𝒟*𝒟` part. -/
lemma DDD (X : Lie N) (t : ℝ) (e : Link ℤ) (z : Pt ℤ) :
    ∑ e' ∈ Lib.Misc.sL z, Lib.Taylor.DDt X t e e' * Lib.Taylor.Dm X t e' z =
      ∑ y ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), (Lib.Taylor.sg e y * lapS y z) •
        Lib.SUChart.ex (adMat X) ((Lib.Misc.kU (midpt e) (ptR y) + Lib.Misc.kU (ptR y) (ptR z)) * t) := by
  simp only [Lib.Taylor.DDt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sum_Sx, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e' _ => ?_
  by_cases hy : Lib.Taylor.sg e' y = 0
  · rw [Dm_kU X t e' y, hy]; simp
  by_cases hz : Lib.Taylor.sg e' z = 0
  · rw [Dm_kU X t e' z, hz]; simp
  have hT : (Lib.SUChart.ex (adMat X) (Lib.Misc.kU (midpt e') (ptR y) * t)).transpose = Lib.SUChart.ex (adMat X) (Lib.Misc.kU (ptR y) (midpt e') * t) := by
    rw [kU_antisymm (midpt e') (ptR y), neg_mul]; exact Lib.SUChart.Ex_transpose X _
  rw [Dm_kU, Dm_kU X t e' y, Dm_kU X t e' z, Matrix.transpose_smul, hT, smul_mul_smul_comm, smul_mul_smul_comm, ex_mul3,
    ← mul_assoc]
  have hw := wA_ends hz hy
  rw [Lib.Resolvent.wA] at hw
  congr 3
  linarith

lemma commute_Ptt (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) (r : ℝ) :
    Commute (Lib.Taylor.Ptt W X t e e') (Lib.SUChart.ex (adMat X) r) := by
  have h : Lib.Taylor.Ptt W X t e e' = Upsilon X t (midpt e) (midpt e') * Lib.Taylor.Phi W X t e e' := by
    rw [Lib.Taylor.Phi, ← Matrix.mul_assoc, Lib.SUChart.Upsilon_inv, Matrix.one_mul]
  rw [h, Lib.SUChart.Upsilon_eq]
  exact (Lib.SUChart.ex_commute _ _ _).mul_left (Lib.Torus.commute_ex ((cmP_adMat W hX).phi hX t e e').symm r)

/-- The function of the left side. -/
lemma PD_fun (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) (z : Pt ℤ) :
    Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (midpt e) (midpt e') (ptR z) * t) * (Lib.Taylor.Phi W X t e e' * (Lib.Taylor.sg e' z • (1 : LieEnd N))) =
      Lib.SUChart.ex (adMat X) (Lib.Misc.kU (ptR z) (midpt e) * t) * (Lib.Taylor.Ptt W X t e e' * Lib.Taylor.Dm X t e' z) := by
  rw [Dm_kU, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
    (commute_Ptt W hX t e e' _).eq, ← Matrix.mul_assoc, ← Lib.SUChart.ex_add, Lib.Taylor.Phi, Lib.SUChart.Upsilon_eq, ← Matrix.mul_assoc, ← Lib.SUChart.ex_add]
  congr 3
  rw [Lib.Resolvent.wA, kU_antisymm (midpt e) (midpt e'), kU_antisymm (midpt e) (ptR z)]
  ring

/-- The function of the right side. -/
lemma DL_fun (X : Lie N) (t : ℝ) (e : Link ℤ) (y z : Pt ℤ) :
    Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (midpt e) (ptR y) (ptR z) * t) * ((Lib.Taylor.sg e y • (1 : LieEnd N)) * (lapS y z • (1 : LieEnd N))) =
      Lib.SUChart.ex (adMat X) (Lib.Misc.kU (ptR z) (midpt e) * t) * ((Lib.Taylor.sg e y * lapS y z) •
        Lib.SUChart.ex (adMat X) ((Lib.Misc.kU (midpt e) (ptR y) + Lib.Misc.kU (ptR y) (ptR z)) * t)) := by
  rw [smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, ← Lib.SUChart.ex_add]
  congr 2
  rw [Lib.Resolvent.wA, kU_antisymm (midpt e) (ptR z)]
  ring

/-- **`𝒫(t)𝒟(t) = 𝒟(t)𝒟(t)*𝒟(t)`** near `t = 0`. -/
lemma PD_eq {ε : ℝ} {K : Construction N ε} (hI : M2.Image.Stmt N ε K) (W : LocalAction N c Cj) {X : Lie N}
    (hX : ‖X‖ ≤ 1) (e : Link ℤ) (z : Pt ℤ) : ∀ᶠ t in 𝓝 (0 : ℝ),
    ∑ e' ∈ Lib.Misc.sL z, Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (midpt e) (midpt e') (ptR z) * t) *
        (Lib.Taylor.Phi W.toLocalTerms X t e e' * (Lib.Taylor.sg e' z • (1 : LieEnd N))) =
      ∑ y ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (midpt e) (ptR y) (ptR z) * t) *
        ((Lib.Taylor.sg e y • (1 : LieEnd N)) * (lapS y z • (1 : LieEnd N))) := by
  obtain ⟨t₀, ht₀, h⟩ := Lib.Laplace.image_all hI
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) ht₀] with t ht
  have ht' : |t| ≤ t₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  have hK : ∑ e' ∈ Lib.Misc.sL z, Lib.Taylor.Kt W.toLocalTerms X t e e' * Lib.Taylor.Dm X t e' z = 0 :=
    Lib.Laplace.KD_sum W.toLocalTerms hX t (fun e Y => h X hX t ht' c Cj W e Y) e z
  simp only [PD_fun W.toLocalTerms hX, DL_fun]
  rw [← Matrix.mul_sum, ← Matrix.mul_sum, ← DDD]
  simp only [Lib.Taylor.Ptt, Matrix.add_mul]
  rw [Finset.sum_add_distrib, hK, zero_add]

/-! ## The convolutions -/

lemma vU_LP (n : ℕ) (x z : Pt ℤ) (i : Dir) : vU N n (x, some i) (z, none) =
    Lib.Taylor.tcM_Scaling n fun _ : ℝ => Lib.Taylor.sg (x, i) z • (1 : LieEnd N) := by
  show (if n = 0 then Lib.Taylor.sg (x, i) z • (1 : LieEnd N) else 0) = _
  split_ifs with h
  · subst h; rw [Lib.Taylor.tcM_zero_const]
  · rw [Lib.Taylor.tcM_const_Scaling _ h]

lemma vU_zero {n : ℕ} {x z : Pt ℤ} {i : Dir} (h : Lib.Taylor.sg (x, i) z = 0) : vU N n (x, some i) (z, none) = 0 := by
  show (if n = 0 then Lib.Taylor.sg (x, i) z • (1 : LieEnd N) else 0) = _
  rw [h, zero_smul, ite_self]

lemma pU_PP' (W : LocalTerms N c Cj) (X : Lie N) (n : ℕ) (y z : Pt ℤ) : pU W X n (y, none) (z, none) =
    Lib.Taylor.tcM_Scaling n fun _ : ℝ => lapS y z • (1 : LieEnd N) := by
  rw [pU_PP]
  split_ifs with h
  · subst h; rw [Lib.Taylor.tcM_zero_const]
  · rw [Lib.Taylor.tcM_const_Scaling _ h]

lemma pos_some (x : Pt ℤ) (i : Dir) : padS.pos (x, some i) = midpt (x, i) := rfl

lemma pos_none (x : Pt ℤ) : padS.pos (x, none) = ptR x := pos_eP x

/-- **`p ⊛ v = v ⊛ p`.** -/
theorem conv_pv {ε : ℝ} {K : Construction N ε} (hI : M2.Image.Stmt N ε K) (W : LocalAction N c Cj) {X : Lie N}
    (hX : ‖X‖ ≤ 1) {m : ℕ} (hm : m ≤ 2) :
    Lib.Resolvent.conv X padS padS padS (pU W.toLocalTerms X) (vU N) m = Lib.Resolvent.conv X padS padS padS (vU N) (pU W.toLocalTerms X) m := by
  funext u u''
  obtain ⟨x, o⟩ := u
  obtain ⟨z, o''⟩ := u''
  have hz1 : o = none ∨ o'' ≠ none → Lib.Resolvent.conv X padS padS padS (pU W.toLocalTerms X) (vU N) m (x, o) (z, o'') = 0 := by
    intro h
    refine (tsum_congr fun s' => convTerm_eq_zero _ _ _ _ _ fun a b => ?_).trans tsum_zero
    obtain ⟨y, o'⟩ := s'
    cases o' with
    | none => rw [show vU N b (y, none) (z, o'') = 0 by cases o'' <;> rfl, mul_zero]
    | some j =>
      rcases h with rfl | h
      · rw [pU_PL, zero_mul]
      · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 h
        rw [show vU N b (y, some j) (z, some i) = 0 from rfl, mul_zero]
  have hz2 : o = none ∨ o'' ≠ none → Lib.Resolvent.conv X padS padS padS (vU N) (pU W.toLocalTerms X) m (x, o) (z, o'') = 0 := by
    intro h
    refine (tsum_congr fun s' => convTerm_eq_zero _ _ _ _ _ fun a b => ?_).trans tsum_zero
    obtain ⟨y, o'⟩ := s'
    rcases h with rfl | h
    · rw [show vU N a (x, none) (y, o') = 0 by cases o' <;> rfl, zero_mul]
    · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 h
      cases o' with
      | none => rw [pU_PL, mul_zero]
      | some j => rw [show vU N a (x, o) (y, some j) = 0 by cases o <;> rfl, zero_mul]
  by_cases h : o = none ∨ o'' ≠ none
  · rw [hz1 h, hz2 h]
  rw [not_or, not_not] at h
  obtain ⟨ho, rfl⟩ := h
  obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ho
  unfold Lib.Resolvent.conv
  rw [tsum_eq_sum (s := (Lib.Misc.sL z).image eL), Finset.sum_image fun _ _ _ _ h => eL_inj h,
    tsum_eq_sum (s := ({x, Link.tgt (x, i)} : Finset (Pt ℤ)).image eP), Finset.sum_image fun _ _ _ _ h => eP_inj h]
  · have h1 : ∀ e' : Link ℤ, Lib.Resolvent.convTerm X padS padS padS (pU W.toLocalTerms X) (vU N) m (x, some i) (eL e') (z, none) =
        Lib.Taylor.tcM_Scaling m fun t => Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (midpt (x, i)) (midpt e') (ptR z) * t) *
          (Lib.Taylor.Phi W.toLocalTerms X t (x, i) e' * (Lib.Taylor.sg e' z • (1 : LieEnd N))) := fun e' => by
      have h := convTerm_tcM (f := pU W.toLocalTerms X) (g := vU N) X padS padS padS hm (s := (x, some i)) (s' := eL e')
        (s'' := (z, none)) (smM_Phi W.toLocalTerms hX (x, i) e') (Lib.Taylor.SmM.const (Lib.Taylor.sg e' z • 1))
        (fun n hn => pU_LL _ X hn _ _ _ _) (fun n _ => vU_LP n _ _ _)
      rwa [pos_some, pos_none, pos_eL] at h
    have h2 : ∀ y : Pt ℤ, Lib.Resolvent.convTerm X padS padS padS (vU N) (pU W.toLocalTerms X) m (x, some i) (eP y) (z, none) =
        Lib.Taylor.tcM_Scaling m fun t => Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (midpt (x, i)) (ptR y) (ptR z) * t) *
          ((Lib.Taylor.sg (x, i) y • (1 : LieEnd N)) * (lapS y z • (1 : LieEnd N))) := fun y => by
      have h := convTerm_tcM (f := vU N) (g := pU W.toLocalTerms X) X padS padS padS hm (s := (x, some i)) (s' := eP y)
        (s'' := (z, none)) (Lib.Taylor.SmM.const (Lib.Taylor.sg (x, i) y • 1)) (Lib.Taylor.SmM.const (lapS y z • 1))
        (fun n _ => vU_LP n _ _ _) (fun n _ => pU_PP' _ X n _ _)
      rwa [pos_some, pos_none, pos_eP] at h
    simp only [h1, h2]
    have hs1 : ∀ e' : Link ℤ, Lib.Taylor.SmM fun t => Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (midpt (x, i)) (midpt e') (ptR z) * t) *
        (Lib.Taylor.Phi W.toLocalTerms X t (x, i) e' * (Lib.Taylor.sg e' z • (1 : LieEnd N))) := fun e' =>
      (Lib.Taylor.smM_ex _ _).mul ((smM_Phi _ hX _ _).mul (Lib.Taylor.SmM.const _))
    have hs2 : ∀ y : Pt ℤ, Lib.Taylor.SmM fun t => Lib.SUChart.ex (adMat X) (Lib.Resolvent.wA (midpt (x, i)) (ptR y) (ptR z) * t) *
        ((Lib.Taylor.sg (x, i) y • (1 : LieEnd N)) * (lapS y z • (1 : LieEnd N))) := fun y =>
      (Lib.Taylor.smM_ex _ _).mul ((Lib.Taylor.SmM.const _).mul (Lib.Taylor.SmM.const _))
    rw [← Lib.Resolvent.tcM_sum' _ hs1 hm, ← Lib.Resolvent.tcM_sum' _ hs2 hm]
    exact Lib.Taylor.tcM_congr (PD_eq hI W hX (x, i) z) m
  · rintro ⟨y, o'⟩ hy
    refine convTerm_eq_zero _ _ _ _ _ fun a b => ?_
    cases o' with
    | some j => rw [show vU N a (x, some i) (y, some j) = 0 from rfl, zero_mul]
    | none =>
      have h0 : Lib.Taylor.sg (x, i) y = 0 := by
        by_contra hc
        refine hy (Finset.mem_image.2 ⟨y, ?_, rfl⟩)
        rcases Lib.Resolvent.sg_ne hc with rfl | rfl <;> simp
      rw [vU_zero h0, zero_mul]
  · rintro ⟨y, o'⟩ hy
    refine convTerm_eq_zero _ _ _ _ _ fun a b => ?_
    cases o' with
    | none => rw [pU_LP, zero_mul]
    | some j =>
      have h0 : Lib.Taylor.sg (y, j) z = 0 := Lib.Taylor.sg_eq_zero fun hc => hy (Finset.mem_image.2 ⟨(y, j), hc, rfl⟩)
      rw [vU_zero h0, mul_zero]

/-! ## The symbols -/

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The star product of the symbols is the symbol of the convolution. -/
lemma stp_symF (X : Lie N) {f h : ℕ → Us → Us → LieEnd N} (hm : ∀ n, MomK padL padL (f n))
    (ht : ∀ n, TIK padL padL (h n)) (hmh : ∀ n, MomK padL padL (h n)) {n : ℕ} (hn : n ≤ 2) {k : Dir → ℝ} (hk : k ∈ Om) :
    stp (AmU X) (symF f) (symF h) n k = symU (Lib.Resolvent.conv X padS padS padS f h n) k := by
  ext ⟨o, α⟩ ⟨o'', β⟩
  rw [← SS_eq_stp X hm (sm_symF hmh) hn o o'' α β hk]
  exact ((symb_conv (dS := padS) (dS' := padS) (dS'' := padS) X rfl rfl rfl ht (fun a _ => hm a) (fun b _ => hmh b) hn
    o o'' α β k).2).symm

/-- **`p̂ ⋆ v̂ = v̂ ⋆ p̂`.** -/
theorem stp_pv {ε : ℝ} {K : Construction N ε} (hI : M2.Image.Stmt N ε K) (W : LocalAction N c Cj) {X : Lie N}
    (hX : ‖X‖ ≤ 1) (n : ℕ) : EqOn (stp (AmU X) (symF (pU W.toLocalTerms X)) (symF (vU N)) n)
      (stp (AmU X) (symF (vU N)) (symF (pU W.toLocalTerms X)) n) Om := by
  intro k hk
  by_cases hn : n ≤ 2
  · rw [stp_symF X (momK_pU _ hX) tik_vU momK_vU hn hk, stp_symF X momK_vU (tik_pU _ hX) (momK_pU _ hX) hn hk,
      conv_pv hI W hX hn]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    simp only [stp]

end YMFlow.M3.Proofs.Kernels
