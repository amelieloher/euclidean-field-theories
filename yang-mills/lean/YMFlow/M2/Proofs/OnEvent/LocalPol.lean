module

public import YMFlow.M2.Proofs.OnEvent.TaylorGT
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym03

/-!
# OnEvent: the operators of the formal averages as local polynomials (09:336-343)

The coefficients of the series `dop (Lam T y) L` agree, on the fine fields which vanish on the tree, with
polynomials in the variables of the blocks of the coarse links of `L`, with bounded coefficients: up to a constant
they are local at the base points of these links (the hypothesis of l.polynomials).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open Finset YMFlow YMFlow.Lib.Poly YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {Lc Lf : ℕ+}

/-! ## The weighted sum of the coefficients -/

/-- The weight of `IsLocalAt`. -/
def wY {b : ℕ} (ν : ℝ) (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (s : LocalVar b Lc Lf N →₀ ℕ) : ℝ :=
  Real.exp (ν * (s.support.sup fun v => LocalVar.dist h 𝒴 v : ℕ))

theorem isLocalAt_iff {b : ℕ} (ν : ℝ) (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc)))
    (p : MvPolynomial (LocalVar b Lc Lf N) ℝ) : IsLocalAt h p 𝒴 ν ↔ wsum (wY ν h 𝒴) p ≤ 1 := Iff.rfl

theorem wY_nonneg {b : ℕ} (ν : ℝ) (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc)))
    (s : LocalVar b Lc Lf N →₀ ℕ) : 0 ≤ wY ν h 𝒴 s := (Real.exp_pos _).le

theorem wY_add_le {b : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc)))
    (s t : LocalVar b Lc Lf N →₀ ℕ) : wY ν h 𝒴 (s + t) ≤ wY ν h 𝒴 s * wY ν h 𝒴 t := by
  classical
  unfold wY
  rw [← Real.exp_add, ← mul_add, ← Nat.cast_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.sup_le fun v hv => ?_)) hν)
  rcases Finset.mem_union.1 (Finsupp.support_add hv) with h1 | h1
  · exact (Finset.le_sup (f := fun v => LocalVar.dist h 𝒴 v) h1).trans (Nat.le_add_right _ _)
  · exact (Finset.le_sup (f := fun v => LocalVar.dist h 𝒴 v) h1).trans (Nat.le_add_left _ _)

theorem wsum_mul_le' {σ : Type} {w : (σ →₀ ℕ) → ℝ} (hw : ∀ s, 0 ≤ w s) (hm : ∀ s t, w (s + t) ≤ w s * w t)
    (p q : MvPolynomial σ ℝ) : wsum w (p * q) ≤ wsum w p * wsum w q := by
  have e : p * q = ∑ s ∈ p.support, ∑ t ∈ q.support, MvPolynomial.monomial (s + t) (p.coeff s * q.coeff t) := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p, ← MvPolynomial.support_sum_monomial_coeff q]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  refine (wsum_sum_le hw _ _).trans ?_
  unfold wsum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun s _ => (wsum_sum_le hw _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  refine (wsum_monomial_le _ _).trans ?_
  rw [abs_mul]
  calc _ ≤ w s * w t * (|p.coeff s| * |q.coeff t|) := mul_le_mul_of_nonneg_right (hm s t) (by positivity)
    _ = _ := by ring

/-- Bounds for the coefficients and the degree. -/
def Nice {b : ℕ} (ν : ℝ) (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (P : ℝ) (d : ℕ)
    (p : MvPolynomial (LocalVar b Lc Lf N) ℝ) : Prop := wsum (wY ν h 𝒴) p ≤ P ∧ p.totalDegree ≤ d

section Nice

variable {b : ℕ} {ν : ℝ} {h : (Lf : ℕ) = b * Lc} {𝒴 : Finset (Pt (Torus Lc))} {P Q : ℝ} {d d' : ℕ}
  {p q : MvPolynomial (LocalVar b Lc Lf N) ℝ}

theorem Nice.mono (hp : Nice ν h 𝒴 P d p) (h1 : P ≤ Q) (h2 : d ≤ d') : Nice ν h 𝒴 Q d' p :=
  ⟨hp.1.trans h1, hp.2.trans h2⟩

theorem nice_zero (hP : 0 ≤ P) : Nice ν h 𝒴 P d (0 : MvPolynomial (LocalVar b Lc Lf N) ℝ) :=
  ⟨by rw [wsum_zero]; exact hP, by simp⟩

theorem nice_C (a : ℝ) : Nice ν h 𝒴 |a| d (MvPolynomial.C a : MvPolynomial (LocalVar b Lc Lf N) ℝ) := by
  refine ⟨(wsum_monomial_le _ _).trans (le_of_eq ?_), by simp⟩
  simp [wY]

theorem Nice.sum {ι : Type} (S : Finset ι) {Ps : ι → ℝ} {ps : ι → MvPolynomial (LocalVar b Lc Lf N) ℝ}
    (hp : ∀ i ∈ S, Nice ν h 𝒴 (Ps i) d (ps i)) : Nice ν h 𝒴 (∑ i ∈ S, Ps i) d (∑ i ∈ S, ps i) :=
  ⟨(wsum_sum_le (wY_nonneg ν h 𝒴) _ _).trans (Finset.sum_le_sum fun i hi => (hp i hi).1),
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hp i hi).2)⟩

theorem Nice.add (hp : Nice ν h 𝒴 P d p) (hq : Nice ν h 𝒴 Q d q) : Nice ν h 𝒴 (P + Q) d (p + q) := by
  have := Nice.sum (ν := ν) (h := h) (𝒴 := 𝒴) (d := d) (univ : Finset (Fin 2)) (Ps := ![P, Q]) (ps := ![p, q])
    (by intro i _; fin_cases i; exacts [hp, hq])
  simpa [Fin.sum_univ_two] using this

theorem Nice.smul (hp : Nice ν h 𝒴 P d p) (a : ℝ) : Nice ν h 𝒴 (|a| * P) d (a • p) :=
  ⟨(wsum_smul_le (wY_nonneg ν h 𝒴) a p).trans (mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _)),
    (MvPolynomial.totalDegree_smul_le a p).trans hp.2⟩

theorem Nice.neg (hp : Nice ν h 𝒴 P d p) : Nice ν h 𝒴 P d (-p) := by
  have := hp.smul (-1)
  simpa using this

theorem Nice.nonneg (hp : Nice ν h 𝒴 P d p) : 0 ≤ P :=
  (Finset.sum_nonneg fun s _ => mul_nonneg (wY_nonneg ν h 𝒴 s) (abs_nonneg _)).trans hp.1

theorem Nice.mul (hν : 0 ≤ ν) (hp : Nice ν h 𝒴 P d p) (hq : Nice ν h 𝒴 Q d' q) :
    Nice ν h 𝒴 (P * Q) (d + d') (p * q) :=
  ⟨(wsum_mul_le' (wY_nonneg ν h 𝒴) (wY_add_le hν h 𝒴) p q).trans (mul_le_mul hp.1 hq.1
    (Finset.sum_nonneg fun s _ => mul_nonneg (wY_nonneg ν h 𝒴 s) (abs_nonneg _)) hp.nonneg),
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem Nice.prod (hν : 0 ≤ ν) : ∀ {j : ℕ} {ps : Fin j → MvPolynomial (LocalVar b Lc Lf N) ℝ},
    (∀ i, Nice ν h 𝒴 P 1 (ps i)) → Nice ν h 𝒴 (P ^ j) j (∏ i, ps i)
  | 0, ps, _ => by
    have := nice_C (ν := ν) (h := h) (𝒴 := 𝒴) (d := 0) (N := N) (1 : ℝ)
    simpa using this
  | j + 1, ps, hp => by
    rw [Fin.prod_univ_succ, pow_succ']
    exact ((hp 0).mul hν (Nice.prod hν fun i => hp i.succ)).mono le_rfl (by omega)

/-- The bounds for the first coefficients of a series. -/
def NiceS (ν : ℝ) (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc))) (n : ℕ) (P : ℝ) (d : ℕ)
    (F : PowerSeries (MvPolynomial (LocalVar b Lc Lf N) ℝ)) : Prop :=
  ∀ k ≤ n, Nice ν h 𝒴 P d (PowerSeries.coeff k F)

variable {n : ℕ} {F G : PowerSeries (MvPolynomial (LocalVar b Lc Lf N) ℝ)}

theorem NiceS.mul (hν : 0 ≤ ν) (hF : NiceS ν h 𝒴 n P d F) (hG : NiceS ν h 𝒴 n Q d' G) :
    NiceS ν h 𝒴 n (((n : ℝ) + 1) * (P * Q)) (d + d') (F * G) := by
  intro k hk
  rw [PowerSeries.coeff_mul]
  have h1 := Nice.sum (ν := ν) (h := h) (𝒴 := 𝒴) (antidiagonal k) (Ps := fun _ => P * Q) fun x hx =>
    (hF x.1 (by have := mem_antidiagonal.1 hx; omega)).mul hν (hG x.2 (by have := mem_antidiagonal.1 hx; omega))
  refine h1.mono ?_ le_rfl
  rw [Finset.sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
  have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  exact mul_le_mul_of_nonneg_right this (mul_nonneg (hF 0 (Nat.zero_le _)).nonneg (hG 0 (Nat.zero_le _)).nonneg)

theorem NiceS.add (hF : NiceS ν h 𝒴 n P d F) (hG : NiceS ν h 𝒴 n Q d G) : NiceS ν h 𝒴 n (P + Q) d (F + G) :=
  fun k hk => by rw [map_add]; exact (hF k hk).add (hG k hk)

theorem NiceS.neg (hF : NiceS ν h 𝒴 n P d F) : NiceS ν h 𝒴 n P d (-F) :=
  fun k hk => by rw [map_neg]; exact (hF k hk).neg

theorem NiceS.mono (hF : NiceS ν h 𝒴 n P d F) (h1 : P ≤ Q) (h2 : d ≤ d') : NiceS ν h 𝒴 n Q d' F :=
  fun k hk => (hF k hk).mono h1 h2

theorem NiceS.dop {ι : Type} (hν : 0 ≤ ν) (hP : 1 ≤ P)
    {Λ : List ι → PowerSeries (MvPolynomial (LocalVar b Lc Lf N) ℝ)} (L : List ι) (hL : L.length ≤ 3)
    (hΛ : ∀ L', L' ≠ [] → L'.length ≤ 3 → (∀ a ∈ L', a ∈ L) → NiceS ν h 𝒴 n P d (Λ L')) :
    NiceS ν h 𝒴 n (5 * ((n : ℝ) + 1) ^ 2 * P ^ 3) (3 * d) (OnEvent.dop Λ L) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  set m : ℝ := (n : ℝ) + 1
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have p2 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
  have p1 : P ≤ P ^ 2 := by nlinarith
  have m1 : m ≤ m ^ 2 := by nlinarith
  have h1 : P ^ 3 ≤ m ^ 2 * P ^ 3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
  have h2 : m * P ^ 2 ≤ m ^ 2 * P ^ 3 := mul_le_mul m1 p2 (by positivity) (by positivity)
  rcases L with _ | ⟨c, _ | ⟨e, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · intro k _
    simp only [OnEvent.dop, PowerSeries.coeff_one]
    split_ifs
    · have := nice_C (ν := ν) (h := h) (𝒴 := 𝒴) (d := 3 * d) (N := N) (1 : ℝ)
      rw [map_one, abs_one] at this
      exact this.mono (by nlinarith) le_rfl
    · exact nice_zero (by positivity)
  · exact (hΛ [c] (by simp) (by simp) (by simp)).neg.mono (by nlinarith) (by omega)
  · refine (((hΛ [c, e] (by simp) (by simp) (by simp)).neg.mono le_rfl (by omega : d ≤ d + d)).add
      ((hΛ [e] (by simp) (by simp) (by simp)).mul hν (hΛ [c] (by simp) (by simp) (by simp)))).mono ?_ (by omega)
    nlinarith
  · have hA := hΛ [a] (by simp) (by simp) (by simp)
    have hE := hΛ [e] (by simp) (by simp) (by simp)
    have hC := hΛ [c] (by simp) (by simp) (by simp)
    have w := ((((((hΛ [c, e, a] (by simp) (by simp) (by simp)).neg.mono le_rfl (by omega : d ≤ d + d)).add
      ((hΛ [c, a] (by simp) (by simp) (by simp)).mul hν hE)).add (hA.mul hν (hΛ [c, e] (by simp) (by simp) (by simp)))).add
      ((hΛ [e, a] (by simp) (by simp) (by simp)).mul hν hC)).mono le_rfl (by omega : d + d ≤ d + d + d)).add
      ((hA.mul hν hE).mul hν hC).neg
    refine NiceS.mono (by simpa only [OnEvent.dop, sub_eq_add_neg] using w) ?_ (by omega)
    have e1 : m * (m * (P * P) * P) = m ^ 2 * P ^ 3 := by ring
    nlinarith
  · simp only [List.length_cons] at hL; omega

end Nice

/-! ## The variables of the block of a coarse link -/

/-- The coordinates of `Cc K × Lie N`. -/
abbrev CV (K : Construction N ε) : Type := (↥(XB K) × LieIdx N) ⊕ LieIdx N

/-- The basis. -/
def cv (K : Construction N ε) : CV K → Cc K × Lie N
  | Sum.inl a => (Pi.single a.1 (lieBasis N a.2), 0)
  | Sum.inr α => (0, lieBasis N α)

/-- The coordinates. -/
def co (K : Construction N ε) (z : Cc K × Lie N) : CV K → ℝ
  | Sum.inl a => inner ℝ (lieBasis N a.2) (z.1 a.1)
  | Sum.inr α => inner ℝ (lieBasis N α) z.2

theorem sum_co (z : Cc K × Lie N) : ∑ v, co K z v • cv K v = z := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [co, cv]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
    funext e
    rw [Finset.sum_apply, Finset.sum_eq_single e (fun e' _ he' => by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun α _ => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm he'), smul_zero]) (by simp),
      Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_eq_same]
    exact (lieBasis N).sum_repr' (z.1 e)
  · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
    simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
    exact (lieBasis N).sum_repr' z.2

/-- The variables of the block of `f`. -/
def lv (K : Construction N ε) (Lf : ℕ+) (f : Link (Torus Lc)) : CV K → MvPolynomial (LocalVar K.b Lc Lf N) ℝ
  | Sum.inl a => fineVar K.b Lc Lf (a.1.1.1 + coarseZ K.b (liftPt f.1), a.1.1.2) a.2
  | Sum.inr α => MvPolynomial.X (Sum.inr (f, α))

theorem eval_lv (f : Link (Torus Lc)) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT K.b e → A e = 0) (v : CV K) :
    MvPolynomial.eval (LocalVar.val A B) (lv K Lf f v) = co K (ellR K f ((A, B) : EF N Lf Lc)) v := by
  rcases v with a | α
  · exact eval_fineVar A B hA _ _
  · simp [lv, co, LocalVar.val, ellR_apply]

/-- A homogeneous form in the variables of the block of `f`. -/
def hpol (K : Construction N ε) (Lf : ℕ+) (f : Link (Torus Lc)) {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Cc K × Lie N) ℝ) : MvPolynomial (LocalVar K.b Lc Lf N) ℝ :=
  ∑ σ : Fin j → CV K, MvPolynomial.C (M fun i => cv K (σ i)) * ∏ i, lv K Lf f (σ i)

theorem eval_hpol (f : Link (Torus Lc)) {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Cc K × Lie N) ℝ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    MvPolynomial.eval (LocalVar.val A B) (hpol K Lf f M) = M fun _ => ellR K f ((A, B) : EF N Lf Lc) := by
  set z := ellR K f ((A, B) : EF N Lf Lc)
  have e : (fun _ : Fin j => z) = fun _ => ∑ v, co K z v • cv K v := by rw [sum_co]
  rw [e, ContinuousMultilinearMap.map_sum (f := M), hpol, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, map_mul, MvPolynomial.eval_C, map_prod, smul_eq_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => eval_lv f A B hA _

/-- The radius of the ball read by `q`. -/
def rad (K : Construction N ε) : ℕ := (XB K).sup fun e => pdist e.1 0

theorem coarsePt_eq {b : ℕ} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) :
    coarsePt h y = proj Lf (coarseZ b (liftPt y)) := by
  have h1 := coarsePt_add_proj h 0 (liftPt y)
  have h2 : proj Lc (liftPt y) = y := by funext i; simp [proj, liftPt]
  rw [h2, zero_add, YMFlow.Lib.Graphs.coarsePt_zero h, zero_add] at h1
  exact h1

theorem min_dist_le {𝒴 : Finset (Pt (Torus Lc))} {y : Pt (Torus Lc)} (hy : y ∈ 𝒴)
    (g : Pt (Torus Lc) → ℕ) : ((𝒴.image g).min).untopD 0 ≤ g y := by
  have h1 : (𝒴.image g).min ≤ ((g y : ℕ) : WithTop ℕ) := Finset.min_le (Finset.mem_image_of_mem g hy)
  obtain ⟨m, hm⟩ := Finset.min_of_mem (Finset.mem_image_of_mem g hy)
  rw [hm] at h1 ⊢
  exact WithTop.coe_le_coe.1 h1

theorem nice_lv {ν : ℝ} (hν : 0 ≤ ν) (hb : (Lf : ℕ) = K.b * Lc) (f : Link (Torus Lc)) {𝒴 : Finset (Pt (Torus Lc))}
    (hf : f.1 ∈ 𝒴) (v : CV K) : Nice ν hb 𝒴 (Real.exp (ν * rad K)) 1 (lv K Lf f v) := by
  have hX : ∀ u : LocalVar K.b Lc Lf N, LocalVar.dist hb 𝒴 u ≤ rad K →
      Nice ν hb 𝒴 (Real.exp (ν * rad K)) 1 (MvPolynomial.X u : MvPolynomial (LocalVar K.b Lc Lf N) ℝ) := by
    intro u hu
    refine ⟨(wsum_monomial_le _ _).trans ?_, by simp⟩
    rw [abs_one, mul_one, wY]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.sup_le fun w hw => ?_)) hν)
    have : w = u := by
      have := Finsupp.support_single_subset hw
      simpa using this
    rw [this]; exact hu
  rcases v with ⟨⟨e, he⟩, α⟩ | α
  · simp only [lv, fineVar]
    split_ifs with ht
    · exact nice_zero (Real.exp_pos _).le
    · refine hX _ ((min_dist_le hf _).trans ?_)
      have h1 : proj Lf (e.1 + coarseZ K.b (liftPt f.1)) = proj Lf e.1 + coarsePt hb f.1 := by
        rw [coarsePt_eq]; funext i; simp [proj]
      have h2 : pdist (projLink Lf (e.1 + coarseZ K.b (liftPt f.1), e.2)).1 (coarsePt hb f.1) = pdist (proj Lf e.1) 0 := by
        change pdist (proj Lf (e.1 + coarseZ K.b (liftPt f.1))) _ = _
        rw [h1]; simp [pdist]
      rw [h2]
      exact (pdist_proj_zero_le _).trans (Finset.le_sup (f := fun e : Link ℤ => pdist e.1 0) he)
  · refine hX _ ((min_dist_le hf _).trans ?_)
    change pdist (coarsePt hb f.1) (coarsePt hb f.1) ≤ _
    rw [YMFlow.Lib.LatticeSym.pdist_self]
    exact Nat.zero_le _

/-- The size of a form in the coordinates. -/
def fsz (K : Construction N ε) {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Cc K × Lie N) ℝ) : ℝ :=
  ∑ σ : Fin j → CV K, |M fun i => cv K (σ i)|

theorem nice_hpol {ν : ℝ} (hν : 0 ≤ ν) (hb : (Lf : ℕ) = K.b * Lc) (f : Link (Torus Lc)) {𝒴 : Finset (Pt (Torus Lc))}
    (hf : f.1 ∈ 𝒴) {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Cc K × Lie N) ℝ) :
    Nice ν hb 𝒴 (fsz K M * Real.exp (ν * rad K) ^ j) j (hpol K Lf f M) := by
  rw [fsz, Finset.sum_mul]
  refine Nice.sum _ fun σ _ => ?_
  have := (nice_C (ν := ν) (h := hb) (𝒴 := 𝒴) (d := 0) (N := N) (M fun i => cv K (σ i))).mul hν
    (Nice.prod hν fun i => nice_lv hν hb f hf (σ i))
  rwa [zero_add] at this

/-! ## The series of local polynomials -/

/-- The form of degree `j` of `Gt`. -/
def gfm (K : Construction N ε) (i : Dir) (αs : List (LieIdx N)) (j : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => Cc K × Lie N) ℝ :=
  (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (Gt K i αs) 0

open Classical in
/-- The derivatives of `Y_0 + sY_1 + ⋯` as local polynomials. -/
def Lhat (K : Construction N ε) (Lf : ℕ+) : List (Cs Lc N) → PowerSeries (MvPolynomial (LocalVar K.b Lc Lf N) ℝ)
  | [] => 0
  | b :: L => PowerSeries.mk fun k => if ∀ a ∈ L, a.1 = b.1 then
      (if k + 2 < (b :: L).length then 0 else
        hpol K Lf b.1 (gfm K b.1.2 ((b :: L).map Prod.snd) (k + 2 - (b :: L).length))) else 0

theorem eval_Lhat (hD : DerivNorm.Stmt N) (H : HaarChart N) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (hc : 0 < c)
    (W : Fin (q + 1) → LocalAction N c Cj) (hb : (Lf : ℕ) = K.b * Lc) {y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ}
    (hy : IsY K W H y) (L : List (Cs Lc N)) (hL : L ≠ []) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    PowerSeries.map (MvPolynomial.eval (LocalVar.val A B)) (Lhat K Lf L) =
      PowerSeries.map (MvPolynomial.eval (cW A B)) (Lam (TbT K.params Lc Lf) y L) := by
  ext1 k
  rw [eval_Lam hD H hc W hb hy L hL k A B hA]
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  rw [Finset.sum_eq_single b.1 (fun f _ hf => by rw [itD_eq_zero ⟨b, List.mem_cons_self, wR_ne f b hf⟩]) (by simp),
    PowerSeries.coeff_map, Lhat, PowerSeries.coeff_mk]
  split_ifs with h1 h2
  · rw [map_zero, itD_wR b.1 _ (by simpa using h1),
      itD_tC_lt (sm0_gt K b.1.2) _ (k + 2) (by simpa using h2)]
  · set L := b :: L'
    set αs := L.map Prod.snd with hαs
    have hαl : αs.length = L.length := by simp [hαs]
    have h := itD_tC (v := fun α => ((0 : Cc K), lieBasis N α)) (sm0_gt K b.1.2) αs (k + 2 - L.length)
    rw [show k + 2 - L.length + αs.length = k + 2 by omega] at h
    rw [itD_wR b.1 _ (by simpa [L] using h1), ← hαs, h, eval_hpol b.1 _ A B hA, gfm, tC,
      taylorCoeff_ray (((sm0_gt K b.1.2).itD αs).nat _), _root_.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rfl
  · push Not at h1
    obtain ⟨a, ha, hab⟩ := h1
    rw [map_zero, itD_eq_zero ⟨a, List.mem_cons_of_mem _ ha, wR_ne b.1 a (Ne.symm hab)⟩]

theorem niceS_Lhat (K : Construction N ε) {ν : ℝ} (hν : 0 ≤ ν) (n : ℕ) : ∃ P : ℝ, 1 ≤ P ∧ ∀ (Lf Lc : ℕ+)
    (hb : (Lf : ℕ) = K.b * Lc) (L : List (Cs Lc N)) (𝒴 : Finset (Pt (Torus Lc))), L.length ≤ 3 →
    (∀ b ∈ L, b.1.1 ∈ 𝒴) → NiceS ν hb 𝒴 n P (n + 2) (Lhat K Lf L) := by
  have hfin : ((Set.univ : Set Dir) ×ˢ {αs : List (LieIdx N) | αs.length ≤ 3} ×ˢ Set.Iio (n + 3)).Finite :=
    Set.finite_univ.prod ((List.finite_length_le _ 3).prod (Set.finite_Iio _))
  obtain ⟨P, hP⟩ := (hfin.image fun a : Dir × List (LieIdx N) × ℕ =>
    fsz K (gfm K a.1 a.2.1 a.2.2) * Real.exp (ν * rad K) ^ a.2.2).bddAbove
  refine ⟨max 1 P, le_max_left _ _, fun Lf Lc hb L 𝒴 hL3 hL k hk => ?_⟩
  have hP0 : 0 ≤ max 1 P := zero_le_one.trans (le_max_left _ _)
  rcases L with _ | ⟨b, L⟩
  · rw [Lhat, map_zero]; exact nice_zero hP0
  rw [Lhat, PowerSeries.coeff_mk]
  split_ifs with h1 h2
  · exact nice_zero hP0
  · refine (nice_hpol hν hb b.1 (hL b List.mem_cons_self) _).mono ?_ ?_
    · refine (hP ⟨(b.1.2, (b :: L).map Prod.snd, k + 2 - (b :: L).length), ⟨trivial, ?_, ?_⟩, rfl⟩).trans
        (le_max_right _ _)
      · simpa using hL3
      · simp only [Set.mem_Iio, List.length_cons]; omega
    · simp only [List.length_cons]; omega
  · exact nice_zero hP0

theorem dop_congr {R ι : Type} [CommRing R] {ℓ ℓ' : List ι → R} (L : List ι)
    (he : ∀ L', L' ≠ [] → L'.length ≤ 3 → (∀ b ∈ L', b ∈ L) → ℓ L' = ℓ' L') : dop ℓ L = dop ℓ' L := by
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · rfl
  · simp only [dop]; rw [he [c] (by simp) (by simp) (by simp)]
  · simp only [dop]
    rw [he [c] (by simp) (by simp) (by simp), he [b] (by simp) (by simp) (by simp),
      he [c, b] (by simp) (by simp) (by simp)]
  · simp only [dop]
    rw [he [c] (by simp) (by simp) (by simp), he [b] (by simp) (by simp) (by simp),
      he [a] (by simp) (by simp) (by simp), he [c, b] (by simp) (by simp) (by simp),
      he [c, a] (by simp) (by simp) (by simp), he [b, a] (by simp) (by simp) (by simp),
      he [c, b, a] (by simp) (by simp) (by simp)]
  · rfl

/-- **The operators of the formal averages as local polynomials.** -/
theorem exists_local (hD : DerivNorm.Stmt N) (H : HaarChart N) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (hc : 0 < c) {ν : ℝ}
    (hν : 0 ≤ ν) (n : ℕ) : ∃ P : ℝ, 1 ≤ P ∧ ∀ (Lf Lc : ℕ+) (hb : (Lf : ℕ) = K.b * Lc) (L : List (Cs Lc N))
    (𝒴 : Finset (Pt (Torus Lc))), L.length ≤ 3 → (∀ b ∈ L, b.1.1 ∈ 𝒴) →
    NiceS ν hb 𝒴 n P (3 * (n + 2)) (dop (Lhat K Lf) L) ∧
    ∀ (W : Fin (q + 1) → LocalAction N c Cj) (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ), IsY K W H y →
      ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e, inTreeT K.b e → A e = 0) → ∀ k,
        localEval (PowerSeries.coeff k (dop (Lhat K Lf) L)) A B =
          fP (PowerSeries.coeff k (dop (Lam (TbT K.params Lc Lf) y) L)) A B := by
  obtain ⟨P, hP, h⟩ := niceS_Lhat K hν n
  refine ⟨5 * ((n : ℝ) + 1) ^ 2 * P ^ 3, ?_, fun Lf Lc hb L 𝒴 hL3 hL => ⟨?_, fun W y hy A B hA k => ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have h2 : (1 : ℝ) ≤ P ^ 3 := one_le_pow₀ hP
    nlinarith
  · exact NiceS.dop hν hP L hL3 fun L' _ h3 hs => h Lf Lc hb L' 𝒴 h3 fun b hb' => hL b (hs b hb')
  · have e : PowerSeries.map (MvPolynomial.eval (LocalVar.val A B)) (dop (Lhat K Lf) L) =
        PowerSeries.map (MvPolynomial.eval (cW A B)) (dop (Lam (TbT K.params Lc Lf) y) L) := by
      rw [map_dop, map_dop]
      exact dop_congr L fun L' h1 _ _ => eval_Lhat hD H hc W hb hy L' h1 A B hA
    have := congrArg (PowerSeries.coeff k) e
    rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at this

end YMFlow.M2.Proofs.OnEvent
