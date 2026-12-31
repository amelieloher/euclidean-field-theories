module

public import YMFlow.M3.Proofs.Compare.Comm
public import YMFlow.M3.Proofs.Compare.Loc3

/-!
# l.compare: the commutator lines at a fixed `R`

For a fixed `R` the lines of `χ_R(𝒟ℳ) - 𝒟(χ_Rℳ)` and of `χ_R(ℳ𝒦) - (χ_Rℳ)𝒦` decay (`du_comD`, `du_comN`) and are covariant under the
coarse translations (`cv_comD`, `cv_comN`). Hence the cell of a graph with such a line may be moved (B:300).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward Matrix

variable {N : ℕ}

/-! ## Covariance of functions of two slots -/

section Cov

variable {X : Lie N}

/-- A function of two slots as a matrix of colours. -/
@[expose] def mt {S : Type} (P : (Fin 2 → S × LieIdx N) → T3) (x y : S) : Matrix (LieIdx N) (LieIdx N) T3 := Matrix.of fun α β => P ![(x, α), (y, β)]

theorem cv2_iff {S : Type} {dS : SiteData S} {P : (Fin 2 → S × LieIdx N) → T3} : Cv X dS P ↔ ∀ u x y,
    mt P (dS.shift u x) (dS.shift u y) = (eM X u (dS.pos x))ᵀ * mt P x y * eM X u (dS.pos y) := by
  have key : ∀ u (s : Fin 2 → S) (α : Fin 2 → LieIdx N), ∑ β : Fin 2 → LieIdx N, (∏ r, eM X u (dS.pos (s r)) (β r) (α r)) * P (fun r => (s r, β r)) =
      ((eM X u (dS.pos (s 0)))ᵀ * mt P (s 0) (s 1) * eM X u (dS.pos (s 1))) (α 0) (α 1) := fun u s α => by
    rw [← (finTwoArrowEquiv (LieIdx N)).symm.sum_comp, Fintype.sum_prod_type_right, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Fin.prod_univ_two]
    have e : (fun r => (s r, (finTwoArrowEquiv (LieIdx N)).symm (α', β') r)) = ![(s 0, α'), (s 1, β')] := by
      funext r; fin_cases r <;> rfl
    rw [e]
    show eM X u (dS.pos (s 0)) α' (α 0) * eM X u (dS.pos (s 1)) β' (α 1) * _ = eM X u (dS.pos (s 0)) α' (α 0) * _ * eM X u (dS.pos (s 1)) β' (α 1)
    exact mul_right_comm _ _ _
  constructor
  · intro h u x y
    ext1 α β
    have h1 := (h u ![x, y] ![α, β]).trans (key u ![x, y] ![α, β])
    refine Eq.trans ?_ h1
    exact congrArg P (funext fun r => by fin_cases r <;> rfl)
  · intro h u s α
    rw [key, ← h u (s 0) (s 1)]
    exact congrArg P (funext fun r => by fin_cases r <;> rfl)

theorem cv_adj {b : ℕ} {L : TKer N JSite JSite} (h : Cv X (jointSiteSites b) (lin L)) : Cv X (jointSiteSites b) (lin L.adj) := by
  rw [cv2_iff] at h ⊢
  intro u x y
  have e : ∀ x y, mt (lin L.adj) x y = (mt (lin L) y x)ᵀ := fun x y => rfl
  rw [e, e, h u y x, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The product of two covariant functions of two slots, summed over the middle slot, is covariant. -/
theorem cv_mm {b : ℕ} (hb : 0 < b) {A B : (Fin 2 → JSlot N) → T3} (hA : Cv X (jointSiteSites b) A) (hB : Cv X (jointSiteSites b) B)
    (hs : ∀ e z, Summable fun y => n3 (A ![e, y]) * n3 (B ![y, z])) : Cv X (jointSiteSites b) fun s : Fin 2 → JSlot N => ∑' y, A ![s 0, y] * B ![y, s 1] := by
  have sm : ∀ e z, Sm fun y => A ![e, y] * B ![y, z] := fun e z =>
    Summable.of_nonneg_of_le (fun _ => n3_nonneg _) (fun _ => n3_mul_le _ _) (hs e z)
  rw [cv2_iff] at hA hB ⊢
  have sx : ∀ (e z : JSite) α γ, Sm fun x : JSite => (mt A e x * mt B x z) α γ := fun e z α γ => (sm (e, α) (z, γ)).colours.1
  have ex : ∀ (e z : JSite) α γ, mt (fun s : Fin 2 → JSlot N => ∑' y, A ![s 0, y] * B ![y, s 1]) e z α γ = ∑' x : JSite, (mt A e x * mt B x z) α γ :=
    fun e z α γ => (sm (e, α) (z, γ)).colours.2.symm
  intro u e z
  ext1 α γ
  let E : JSite ≃ JSite := ⟨(jointSiteSites b).shift u, (jointSiteSites b).shift (-u), (sok_jointSite hb).neg u, fun s => by
    have := (sok_jointSite hb).neg (-u) s
    rwa [neg_neg] at this⟩
  rw [ex, ← E.tsum_eq]
  have e1 : ∀ x, (mt A ((jointSiteSites b).shift u e) (E x) * mt B (E x) ((jointSiteSites b).shift u z)) α γ =
      ∑ γ', ∑ α', eM X u ((jointSiteSites b).pos e) α' α * (mt A e x * mt B x z) α' γ' * eM X u ((jointSiteSites b).pos z) γ' γ := fun x => by
    have h1 : mt A ((jointSiteSites b).shift u e) (E x) * mt B (E x) ((jointSiteSites b).shift u z) =
        (eM X u ((jointSiteSites b).pos e))ᵀ * (mt A e x * mt B x z) * eM X u ((jointSiteSites b).pos z) := by
      show mt A ((jointSiteSites b).shift u e) ((jointSiteSites b).shift u x) * mt B ((jointSiteSites b).shift u x) ((jointSiteSites b).shift u z) = _
      rw [hA, hB]
      set E1 := (eM X u ((jointSiteSites b).pos e))ᵀ
      set E2 := eM X u ((jointSiteSites b).pos x) with hE2
      have h0 : E2 * E2ᵀ = 1 := eM_mul_transpose X u _
      calc E1 * mt A e x * E2 * (E2ᵀ * mt B x z * eM X u ((jointSiteSites b).pos z)) =
            E1 * mt A e x * (E2 * E2ᵀ) * mt B x z * eM X u ((jointSiteSites b).pos z) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h0, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    rfl
  rw [tsum_congr e1, Matrix.mul_apply]
  have s1 : ∀ α' γ', Sm fun x => eM X u ((jointSiteSites b).pos e) α' α * (mt A e x * mt B x z) α' γ' * eM X u ((jointSiteSites b).pos z) γ' γ :=
    fun α' γ' => Eq.mp (congrArg Sm (funext fun _ => mul_right_comm _ _ _))
      ((sx e z α' γ').mul_left (eM X u ((jointSiteSites b).pos e) α' α * eM X u ((jointSiteSites b).pos z) γ' γ))
  rw [Summable.tsum_finsetSum fun γ' _ => (Sm.finset_sum _ fun α' _ => s1 α' γ').summable]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  rw [Summable.tsum_finsetSum fun α' _ => (s1 α' γ').summable, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [(((sx e z α' γ').mul_left _).summable).tsum_mul_right, ((sx e z α' γ').summable).tsum_mul_left, ex]
  rfl

theorem Cv.sub {ι S : Type} [Fintype ι] [DecidableEq ι] {dS : SiteData S} {P Q : (ι → S × LieIdx N) → T3} (hP : Cv X dS P) (hQ : Cv X dS Q) :
    Cv X dS fun s => P s - Q s := fun u s α => by
  show P _ - Q _ = _
  rw [hP u s α, hQ u s α, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ => (mul_sub _ _ _).symm

/-- A covariant function of two slots times a weight of the difference of the positions. -/
theorem cv_wt {b : ℕ} (hb : 0 < b) (ψ : (Dir → ℝ) → ℝ) {P : (Fin 2 → JSlot N) → T3} (hP : Cv X (jointSiteSites b) P) :
    Cv X (jointSiteSites b) fun s => ψ ((jointSiteSites b).pos (s 0).1 - (jointSiteSites b).pos (s 1).1) • P s := fun u s α => by
  show ψ ((jointSiteSites b).pos ((jointSiteSites b).shift u (s 0)) - (jointSiteSites b).pos ((jointSiteSites b).shift u (s 1))) • P _ = _
  rw [(sok_jointSite hb).pos, (sok_jointSite hb).pos, add_sub_add_right_eq_sub, hP u s α, Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ => (mul_smul_comm _ _ _).symm

end Cov

/-! ## Decay -/

section Dec

variable {b : ℕ}

theorem vec2 (s : Fin 2 → JSlot N) : ![s 0, s 1] = s := by funext r; fin_cases r <;> rfl

theorem du_of_ed {P : (Fin 2 → JSlot N) → T3} (h : ED b fun x y => P ![x, y]) : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => P := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  refine ⟨c / 4, by positivity, C, hC, K, fun _ s => ?_⟩
  have h1 : n3 (P ![s 0, s 1]) ≤ _ := h (s 0) (s 1)
  rw [vec2] at h1
  set d := enorm4 ((jointSiteSites b).pos (s 0).1 - (jointSiteSites b).pos (s 1).1) with hd
  have hd0 : 0 ≤ d := YMFlow.Lib.Misc.enorm4_nonneg _
  have h2 : dia (jointSiteSites b) s ≤ 4 * d := by
    have := dia_le (jointSiteSites b) s (D := d) fun p q => by
      have e0 : enorm4 (0 : Dir → ℝ) ≤ d := by rw [YMFlow.Lib.Misc.enorm4_zero]; exact hd0
      fin_cases p <;> fin_cases q
      · simpa using e0
      · exact le_rfl
      · exact (YMFlow.Lib.Misc.enorm4_sub_comm _ _).le
      · simpa using e0
    refine this.trans (le_of_eq ?_)
    rw [Fintype.card_fin]; norm_num
  have h3 : wJ b (s 0) ≤ 1 + wt (jointSiteSites b) s := by
    show 1 + _ ≤ _
    linarith [le_wt (jointSiteSites b) s 0]
  have h4 : (0 : ℝ) ≤ wJ b (s 0) := zero_le_one.trans (wS_one_le _ _)
  rw [mul_one]
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h3 K) hC) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (mul_nonneg hC (pow_nonneg (h4.trans h3) K)))

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R)

include hχ hR in
/-- A line cut at `2R` decays. -/
theorem ed_cut {L : TKer N JSite JSite} (h : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L) :
    ED b fun x y => chiR χ R ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1) • lin L ![x, y] := by
  obtain ⟨C, hC, K, h⟩ := pg_line h (fun _ => zero_le_one) (0 : Fin 2) 1
  refine ⟨1, one_pos, C * (2 + 2 * R) ^ K * Real.exp (2 * R), by positivity, K, fun x y => ?_⟩
  set d := enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)
  have hw : 1 ≤ wJ b x := wS_one_le _ _
  rw [n3_smul]
  by_cases h0 : chiR χ R ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1) = 0
  · rw [h0, abs_zero, zero_mul]; positivity
  · have hd : d ≤ 2 * R := not_lt.1 fun h1 => h0 ((isCut_chi hχ hR).zero _ h1)
    have h1 := h () ![x, y]
    simp only [mul_one] at h1
    have h1' : n3 (lin L ![x, y]) ≤ C * (1 + wt (jointSiteSites b) ![x, y]) ^ K := h1
    have h2 : 1 + wt (jointSiteSites b) ![x, y] ≤ (2 + 2 * R) * wJ b x := by
      have e : wt (jointSiteSites b) ![x, y] = enorm4 ((jointSiteSites b).pos x.1) + enorm4 ((jointSiteSites b).pos y.1) := Fin.sum_univ_two _
      have h3 := YMFlow.Lib.Misc.enorm4_le_add ((jointSiteSites b).pos y.1) ((jointSiteSites b).pos x.1)
      rw [YMFlow.Lib.Misc.enorm4_sub_comm] at h3
      have e2 : wJ b x = 1 + enorm4 ((jointSiteSites b).pos x.1) := rfl
      have h4 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos x.1)
      rw [e, e2]
      nlinarith
    have h3 : 1 ≤ Real.exp (2 * R) * Real.exp (-(1 * d)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h5 : 0 ≤ 1 + wt (jointSiteSites b) ![x, y] := by linarith [wt_nonneg (jointSiteSites b) ![x, y]]
    calc _ ≤ 1 * (C * ((2 + 2 * R) * wJ b x) ^ K) := mul_le_mul (YMFlow.Lib.Misc.chiR_abs hχ R _) (h1'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h2 K) hC))
          (n3_nonneg _) zero_le_one
      _ = C * ((2 + 2 * R) * wJ b x) ^ K * 1 := by ring
      _ ≤ C * ((2 + 2 * R) * wJ b x) ^ K * (Real.exp (2 * R) * Real.exp (-(1 * d))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [mul_pow]; ring

end Dec

/-! ## The commutator lines -/

section Main

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
  {M : ℝ → TKer N (Pt ℤ) JLink} (hM : KR (finePtSites K.b) (jointLinkSites K.b) M) {R : ℝ} (hR : 2 ≤ R)

include hM in
theorem kr_DM : KR (jointLinkSites K.b) (jointLinkSites K.b) fun R => (jointDker K.b X (l := 0) ![]).mul (M R) :=
  kr_mul (sok_finePts (YMFlow.Lib.Misc.K_b_pos K)) (finCell_finePt (YMFlow.Lib.Misc.K_b_pos K)) (sbnd_of_bnd (bnd_Dj K X)) hM

include hM hχ in
theorem kr_comD : KR (jointLinkSites K.b) (jointLinkSites K.b) fun R => comD K X χ R (M R) :=
  ((kr_DM K X hM).cutoff (fun R => chiR χ R) fun R y => YMFlow.Lib.Misc.chiR_abs hχ R y).sub (kr_DM K X (kr_cutM K hχ hM))

include hM hχ in
theorem kr_comN : KR (finePtSites K.b) (jointLinkSites K.b) fun R => comN K X W0 χ R (M R) :=
  ((kr_varN K X W0 hM).cutoff (fun R => chiR χ R) fun R y => YMFlow.Lib.Misc.chiR_abs hχ R y).sub (kr_varN K X W0 (kr_cutM K hχ hM))

include hM hχ hR in
theorem ed_cutM : ED K.b (emb Sum.inr Sum.inl (cutM K χ R (M R))) := by
  have h := ed_cut (b := K.b) hχ hR (kg_sN1 K (kg_at hM hR))
  refine Eq.mp (congrArg (ED K.b) (funext fun x => funext fun y => ?_)) h
  rw [← lin_sN_emb, cutM, lin_sN_cut]

include hM hχ hR in
theorem du_comD : DU (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => lin (sG (comD K X χ R (M R))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h1 := ed_cut (b := K.b) hχ hR (kg_sG K (kg_at (kr_DM K X hM) hR) fun _ => zero_le_one)
  have h2 : ED K.b (emb Sum.inl Sum.inr (jointDker K.b X (l := 0) ![])) :=
    Eq.mp (congrArg (ED K.b) (funext fun x => funext fun y => dK_emb K X x y)) (ed_of_vok hb (vok_vD K X 0))
  have h3 := (emb_mul_ed hb Sum.inl_injective Sum.inr_injective Sum.inl_injective h2 (ed_cutM K hχ hM hR)).2
  refine du_of_ed (Eq.mp (congrArg (ED K.b) (funext fun x => funext fun y => ?_)) (h1.sub h3))
  rw [comD, sG_sub, lin_sub, lin_sG_cut, lin_sG_emb ((jointDker K.b X (l := 0) ![]).mul (cutM K χ R (M R)))]

include hM hχ hR in
theorem du_comN : DU (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => lin (sN (comN K X W0 χ R (M R))).adj := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h1 := ed_cut (b := K.b) hχ hR (kg_sN1 K (kg_at (kr_varN K X W0 hM) hR))
  have h2 : ED K.b (emb Sum.inl Sum.inl (jointKker K W0 X)) :=
    Eq.mp (congrArg (ED K.b) (funext fun x => funext fun y => kK_emb K X W0 x y)) (ed_of_vok hb (vok_vP K X W0 1))
  have h3 := (emb_mul_ed hb Sum.inr_injective Sum.inl_injective Sum.inl_injective (ed_cutM K hχ hM hR) h2).2
  refine du_of_ed (Eq.mp (congrArg (ED K.b) (funext fun x => funext fun y => ?_)) (h1.sub h3).tp)
  show _ - _ = _
  rw [lin_adj, comN, sN_sub, lin_sub, lin_sN_cut, lin_sN_emb (varN K W0 X (cutM K χ R (M R)))]
  rfl

include hχ hM hR in
theorem cv_comD (cM : (M R).CommMagnetic X (finePtSites K.b) (jointLinkSites K.b)) : Cv X (jointSiteSites K.b) (lin (sG (comD K X χ R (M R)))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have kM := kg_at hM hR
  have cL : Cv X (jointSiteSites K.b) (lin (sN (M R))) := cv_lin (cm_sN cM)
  have cC : Cv X (jointSiteSites K.b) (lin (sN (cutM K χ R (M R)))) :=
    Eq.mp (congrArg (Cv X (jointSiteSites K.b)) (funext fun s => by
      rw [← vec2 s, cutM, lin_sN_cut]; rfl)) (cv_wt hb (chiR χ R) cL)
  have kC : KP K.b (fun _ : Unit => 1) fun _ => cutM K χ R (M R) := kg_cut kM (YMFlow.Lib.Misc.chiR_abs hχ R)
  have vd := vok_vD K X 0
  have d1 := cv_mm hb (cv_of_vok vd ()) cL (nn_lin hb vd (kg_sN1 K kM))
  have d2 := cv_mm hb (cv_of_vok vd ()) cC (nn_lin hb vd (kg_sN1 K kC))
  refine Eq.mp (congrArg (Cv X (jointSiteSites K.b)) (funext fun s => ?_)) ((cv_wt hb (chiR χ R) d1).sub d2)
  conv_rhs => rw [← vec2 s, comD, sG_sub, lin_sub, lin_sG_cut, lin_DM K X kM, lin_DM K X kC]

include hχ hM hR in
theorem cv_comN (cM : (M R).CommMagnetic X (finePtSites K.b) (jointLinkSites K.b)) :
    Cv X (jointSiteSites K.b) (lin (sN (comN K X W0 χ R (M R))).adj) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have kM := kg_at hM hR
  have cL : Cv X (jointSiteSites K.b) (lin (sN (M R))) := cv_lin (cm_sN cM)
  have cC : Cv X (jointSiteSites K.b) (lin (sN (cutM K χ R (M R)))) :=
    Eq.mp (congrArg (Cv X (jointSiteSites K.b)) (funext fun s => by
      rw [← vec2 s, cutM, lin_sN_cut]; rfl)) (cv_wt hb (chiR χ R) cL)
  have kC : KP K.b (fun _ : Unit => 1) fun _ => cutM K χ R (M R) := kg_cut kM (YMFlow.Lib.Misc.chiR_abs hχ R)
  have vd := vok_vP K X W0 1
  have d1 := cv_mm hb (cv_of_vok vd ()) (cv_adj cL) (nn_lin hb vd (kg_sN1 K kM).adj)
  have d2 := cv_mm hb (cv_of_vok vd ()) (cv_adj cC) (nn_lin hb vd (kg_sN1 K kC).adj)
  refine Eq.mp (congrArg (Cv X (jointSiteSites K.b)) (funext fun s => ?_)) ((cv_wt hb (chiR χ R) d1).sub d2)
  conv_rhs => rw [← vec2 s, lin_adj, comN, sN_sub, lin_sub, lin_sN_cut, lin_MK K X W0 kM, lin_MK K X W0 kC, chiR_even]

end Main

end YMFlow.M3.Proofs.Compare
