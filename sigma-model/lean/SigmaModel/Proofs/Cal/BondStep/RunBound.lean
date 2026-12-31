module

public import SigmaModel.Proofs.Cal.BondStep.Moments
public import SigmaModel.Proofs.Cal.BondStep.Prediction
public import SigmaModel.Proofs.Cal.BondStep.Support
public import SigmaModel.Proofs.Compact.Transfer.Spatial

/-!
# From conditional displacements to the CalBondStep contraction, P2:L4856–4864.
The coefficient of the parent bond is independent of the moment order.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalBondStep

open Compact Stiff Cal

/-- Uniform bounds on the conditional displacement after subtracting its local majorant. -/
structure ResidualEstimate (r : Rules) where
  H₀ : ℝ
  strength : 1 ≤ H₀
  rate : ℝ
  rate_pos : 0 < rate
  mass : ℝ
  mass_pos : 0 < mass
  row_mass : ∀ (R : ℕ) [NeZero R] (x : Site R R),
    ∑ e : Bond R, Real.exp (-rate * bondDistance x e) ≤ mass
  slope : ℝ
  slope_nonneg : 0 ≤ slope
  small : 2*slope*mass ≤ 1/4
  moments : ∀ p : ℝ≥0, 1 ≤ p → ∃ N > 0,
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Reference D true),
      H₀ ≤ s.H → E.Valid r → ∀ (i : Fin s.J),
    ∀ V : Level s true i.succ, V ∈ levelSupport D r.t true i.succ →
      let g := s.grid hs true i
      let K := (D.incoming true i).K
      (∀ x, 3/4 ≤ ‖g.predict r.φ K V x‖) ∧
      ∀ x : g.X,
        let f := fun q : Level s true i.castSucc =>
          max (‖(q x : Amb s.n) - g.T r.φ K V x‖ - slope * g.majorant rate V x) 0
        MemLp f (p : ℝ≥0∞) (stepKernel E i V) ∧
          euclidLp (stepKernel E i V) p f ≤ N * spinNoise (D.b i.val)

private theorem majorant_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0}
    (hp : 1 ≤ p) {g : Grid} {n : ℕ} (V : Ω → Config g.Y n)
    {rate M b : ℝ} (hb : 0 ≤ b) (x : g.X)
    (hm : ∑ e : Bond g.coarse, Real.exp (-rate * bondDistance (g.index x) e) ≤ M)
    (he : ∀ e : Bond g.coarse, MemLp (fun z => chord (V z) e) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => chord (V z) e) ≤ b) :
    MemLp (fun z => g.majorant rate (V z) x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => g.majorant rate (V z) x) ≤ M*b := by
  let a (e : Bond g.coarse) := Real.exp (-rate * bondDistance (g.index x) e)
  let F (e : Bond g.coarse) : Ω → ℝ := a e • fun z => chord (V z) e
  have hF (e : Bond g.coarse) := (he e).1.const_smul (a e)
  have hsum : (fun z => g.majorant rate (V z) x) = ∑ e, F e := by
    funext z
    exact (Finset.sum_apply z Finset.univ F).symm
  refine ⟨memLp_finsetSum Finset.univ (fun e _ => hF e), ?_⟩
  rw [hsum]
  simp only [euclidLp, toReal_eLpNorm]
  refine (lpNorm_sum_le (fun e _ => hF e) (by exact_mod_cast hp)).trans ?_
  calc
    _ ≤ ∑ e, a e * b := by
      apply Finset.sum_le_sum
      intro e _
      rw [lpNorm_const_smul,
        coe_nnnorm, Real.norm_of_nonneg (Real.exp_pos _).le, ← toReal_eLpNorm]
      exact mul_le_mul_of_nonneg_left (he e).2 (Real.exp_pos _).le
    _ ≤ M*b := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hm hb

private theorem compare_spinNoise {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ 2*a) :
    spinNoise a ≤ 2 * spinNoise b := by
  unfold spinNoise
  have h : Real.sqrt b ≤ 2*Real.sqrt a := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt ha.le]
    linarith
  have hs := Real.sqrt_pos.mpr ha
  have ht := Real.sqrt_pos.mpr hb
  rw [← div_eq_mul_inv, le_div_iff₀ ht, inv_mul_le_iff₀ hs]
  simpa only [mul_comm] using h

private theorem lp_chain {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) {f g h : Ω → F}
    (hfg : MemLp (fun z => f z - g z) (p : ℝ≥0∞) μ)
    (hgh : MemLp (fun z => g z - h z) (p : ℝ≥0∞) μ) :
    MemLp (fun z => f z - h z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => f z - h z) ≤
        euclidLp μ p (fun z => f z - g z) + euclidLp μ p (fun z => g z - h z) := by
  have h₁ : MemLp (fun z => (f z - g z) + (g z - h z)) (p : ℝ≥0∞) μ := hfg.add hgh
  have h₂ := lp_add_bound hp hfg hgh
  simpa only [sub_add_sub_cancel] using And.intro h₁ h₂

private theorem measurable_hat_prediction {g : Grid} {n : ℕ} (φ : ℝ → ℝ)
    (K : Matrix g.X g.X ℝ) (x : g.X) : Measurable (fun V : Config g.Y n => g.T φ K V x) := by
  unfold Grid.T Grid.predict hat
  fun_prop

private theorem measurable_majorant {g : Grid} {n : ℕ} (rate : ℝ) (x : g.X) :
    Measurable (fun V : Config g.Y n => g.majorant rate V x) := by
  unfold Grid.majorant chord
  fun_prop

private theorem reverse_displacement {Ω : Type*} [MeasurableSpace Ω]
    {g : Grid} {n : ℕ} {μ : Measure Ω}
    {ν : Measure (Config g.Y n)} [IsProbabilityMeasure ν]
    {k : Kernel (Config g.Y n) (Config g.X n)} [IsMarkovKernel k]
    {p : ℝ≥0} (hp : 1 ≤ p) {N m rate mlt db : ℝ}
    (hN : 0 ≤ N) (hm : 0 ≤ mlt) (hd : 0 ≤ db)
    (V : Ω → Config g.Y n) (Q : Ω → Config g.X n) (hV : Measurable V) (hQ : Measurable Q)
    (hμ : μ.map (fun z => (V z,Q z)) = ν ⊗ₘ k)
    {φ : ℝ → ℝ} {K : Matrix g.X g.X ℝ}
    (hmass : ∀ x : g.X, ∑ e : Bond g.coarse, Real.exp (-rate * bondDistance (g.index x) e) ≤ m)
    (hpoint : ∀ᵐ v ∂ν, ∀ x : g.X,
      let f := fun q : Config g.X n =>
        max (‖(q x : Amb n) - g.T φ K v x‖ - mlt * g.majorant rate v x) 0
      MemLp f (p : ℝ≥0∞) (k v) ∧ euclidLp (k v) p f ≤ N)
    (hbond : ∀ e : Bond g.coarse,
      MemLp (fun z => chord (V z) e) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => chord (V z) e) ≤ db) :
    fieldLpLe μ p (fun z (x : g.X) => (Q z x : Amb n) - g.T φ K (V z) x)
      (mlt*m*db + N) := by
  intro x
  let F := fun z : Config g.Y n × Config g.X n =>
    max (‖(z.2 x : Amb n) - g.T φ K z.1 x‖ - mlt*g.majorant rate z.1 x) 0
  let pair := fun z : Ω => (V z,Q z)
  let J := fun z : Ω => g.majorant rate (V z) x
  have hx : Measurable (fun q : Config g.X n => (q x : Amb n)) :=
    measurable_subtype_coe.comp (measurable_pi_apply x)
  have hT := measurable_hat_prediction (n := n) φ K x
  have hJ' := measurable_majorant (n := n) rate x
  have hFm : Measurable F := ((((hx.comp measurable_snd).sub (hT.comp measurable_fst)).norm).sub
    ((hJ'.comp measurable_fst).const_mul mlt)).max measurable_const
  have hp₂ : Measurable pair := hV.prodMk hQ
  have hFp := lp_compProd (ν := ν) (K := k) (zero_lt_one.trans_le hp)
    hFm hN (hpoint.mono fun _ h => h x)
  rw [← hμ] at hFp
  have hFmem := (memLp_map_measure_iff hFm.aestronglyMeasurable hp₂.aemeasurable).mp hFp.1
  have hFb := (lp_map hp₂ hFm).symm.le.trans hFp.2
  have hJ := majorant_lp hp V hd x (hmass x) hbond
  have hJm := hJ.1.const_smul mlt
  have hJb : euclidLp μ p (mlt • J) ≤ mlt * m * db := by
    rw [euclidLp, toReal_eLpNorm, lpNorm_const_smul, coe_nnnorm,
      Real.norm_of_nonneg hm, ← toReal_eLpNorm, ← euclidLp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hJ.2 hm
  have hZ := (hx.comp hQ).sub (hT.comp hV)
  have hmono := lp_mono_bound hZ.aestronglyMeasurable (hJm.add hFmem) (ae_of_all _ fun z => by
    change ‖(Q z x : Amb n) - g.T φ K (V z) x‖ ≤ ‖mlt * J z + F (pair z)‖
    refine le_trans ?_ (le_abs_self _)
    have h := le_max_left (‖(Q z x : Amb n) - g.T φ K (V z) x‖ - mlt * J z) 0
    change _ ≤ F (pair z) at h
    linarith)
  exact ⟨hmono.1, hmono.2.trans ((lp_add_bound hp hJm hFmem).trans (add_le_add hJb hFb))⟩

/-- The normalized prediction bound with its contraction margin on the chosen block size. -/
structure PredictionEstimate (r : Rules) where
  A : ℝ
  positive : 0 < A
  small : A/r.L ≤ 1/4
  moment : ∀ (g : Grid), 0 < g.L → ∀ φ K,
      g.PredictionBound φ K r.aPred r.B → (∀ x, ∑ Y, g.P φ K x Y = 1) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0), 1 ≤ p →
      ∀ {n : ℕ} (V : Ω → Config g.Y n), Measurable V →
      (∀ᵐ z ∂μ, ∀ x, 3/4 ≤ ‖g.predict φ K (V z) x‖) →
      ∀ d : ℝ, 0 ≤ d →
      (∀ e : Bond g.coarse, MemLp (fun z => chord (V z) e) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => chord (V z) e) ≤ d) →
      (∀ x, euclidLp μ p (fun z => g.T φ K (V z) x - (V z (g.index x) : Amb n)) ≤ A*d) ∧
      ∀ e : Bond g.fine, euclidLp μ p (fun z => g.T φ K (V z) e.1 - g.T φ K (V z) e.tip) ≤
        A / g.L * d

theorem large_prediction : ForLargeRules (fun r => Nonempty (PredictionEstimate r)) := by
  intro k _ _ _ _ _ _ _ _ _ _ hB ha _ _ _ _
  obtain ⟨A, hA, h⟩ := prediction_lp ha hB
  refine ⟨max 2 ⌈4*A⌉₊, le_max_left _ _, fun L hL _ core hc hcL _ _ _ _ _ _ _ => ?_⟩
  refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r hr _ _ _ _ _ _ _ _ => ?_⟩⟩
  have hk : r.toRuleCore.starred = k.starred := (congrArg RuleCore.starred hr).trans hc
  simp only [RuleCore.starred, Prod.mk.injEq] at hk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hB', ha'⟩ := hk
  have hL' : r.L = L := (congrArg RuleCore.L hr).trans hcL
  have hLpos : (0 : ℝ) < r.L := by rw [hL']; exact_mod_cast (by omega : 0 < L)
  have hA' : 4*A ≤ (r.L : ℝ) := by
    rw [hL']
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  refine ⟨A, hA, (div_le_iff₀ hLpos).mpr (by linarith), ?_⟩
  rw [show r.aPred = k.aPred from ha', show r.B = k.B from hB']
  exact h

private theorem difference_mem {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ≥0} {f g : Ω → F}
    (hF : AEStronglyMeasurable (fun z => f z - g z) μ)
    (h : ∀ᵐ z ∂μ, ‖f z‖ = 1 ∧ ‖g z‖ = 1) :
    MemLp (fun z => f z - g z) (p : ℝ≥0∞) μ := by
  refine MemLp.of_bound hF 2 (h.mono fun z hz => (norm_sub_le _ _).trans ?_)
  norm_num [hz.1,hz.2]

private theorem closing_estimates {Ω : Type*} [MeasurableSpace Ω]
    {g : Grid} {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p)
    (V : Ω → Config g.Y n) (Q : Ω → Config g.X n) (hV : Measurable V)
    (T : Ω → g.X → Amb n) (hT : ∀ x, Measurable (fun z => T z x))
    (hunit : ∀ᵐ z ∂μ, ∀ x, ‖T z x‖ = 1)
    {a db N : ℝ} (hd : 0 ≤ db)
    (hQb : fieldLpLe μ p (fun z x => (Q z x : Amb n) - T z x) (db/8 + N))
    (hTv : ∀ x, euclidLp μ p (fun z => T z x - (V z (g.index x) : Amb n)) ≤ a*db)
    (hTb : ∀ e : Bond g.fine, euclidLp μ p (fun z => T z e.1 - T z e.tip) ≤ db/4) :
    (∀ e : Bond g.fine, euclidLp μ p (fun z => chord (Q z) e) ≤ db/2 + 2*N) ∧
    fieldLpLe μ p (fun z x => (Q z x : Amb n) - (V z (g.index x) : Amb n))
      ((a+1)*db + N) := by
  have hv (x : g.Y) : Measurable (fun z => (V z x : Amb n)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp hV)
  constructor
  · intro e
    have he := difference_mem (μ := μ) (p := p) ((hT e.1).sub (hT e.tip)).aestronglyMeasurable
      (hunit.mono fun z hz => ⟨hz e.1,hz e.tip⟩)
    have hrev_eq : (fun z => T z e.tip - (Q z e.tip : Amb n)) =
        -(fun z => (Q z e.tip : Amb n) - T z e.tip) := by
      funext z
      exact (neg_sub _ _).symm
    have hrev : MemLp (fun z => T z e.tip - (Q z e.tip : Amb n)) (p : ℝ≥0∞) μ :=
      hrev_eq ▸ (hQb e.tip).1.neg
    have hrev' : euclidLp μ p (fun z => T z e.tip - (Q z e.tip : Amb n)) ≤ db/8+N := by
      unfold euclidLp
      rw [show (fun z => T z e.tip - (Q z e.tip : Amb n)) =
        -(fun z => (Q z e.tip : Amb n) - T z e.tip) by funext z; exact (neg_sub _ _).symm,
        toReal_eLpNorm, lpNorm_neg, ← toReal_eLpNorm]
      exact (hQb e.tip).2
    have ht := lp_chain hp (hQb e.1).1 (lp_chain hp he hrev).1
    have ht' := lp_chain hp he hrev
    rw [show (fun z => chord (Q z) e) = fun z => ‖(Q z e.1 : Amb n) - Q z e.tip‖ by rfl,
      euclidLp, eLpNorm_norm _ ht.1.aestronglyMeasurable, ← euclidLp]
    linarith [ht.2, ht'.2, (hQb e.1).2, hrev', hTb e]
  · intro x
    have ht := difference_mem (μ := μ) (p := p) ((hT x).sub (hv (g.index x))).aestronglyMeasurable
      (hunit.mono fun z hz => ⟨hz x, by simp⟩)
    have hh := lp_chain hp (hQb x).1 ht
    refine ⟨hh.1, ?_⟩
    linarith [hh.2, (hQb x).2, hTv x, show (a+1)*db = a*db+db by ring]

theorem run_estimate {r : Rules} (P : PredictionEstimate r) (R : ResidualEstimate r) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ p : ℝ≥0, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
      Cal.Supported ν (levelSupport D r.t true w) →
    ∀ (i : Fin s.J), i.succ ≤ w →
      let μ := E.restart w ν
      let g := s.grid hs true i
      bondLp true i.castSucc hs μ p ≤
        bondLp true i.succ hs μ p / 2 + C * spinNoise (D.b (i.val+1 : ℕ)) ∧
      fieldLpLe μ p (fun z (x : g.X) =>
        (z.v i.castSucc x : Amb s.n) - (z.v i.succ (g.index x) : Amb s.n))
        (C * (spinNoise (D.b (i.val+1 : ℕ)) + bondLp true i.succ hs μ p)) := by
  refine ⟨R.H₀,R.strength,?_⟩
  intro p hp
  obtain ⟨N, hN, hres⟩ := R.moments p hp
  refine ⟨P.A+1+4*N, by linarith [P.positive], ?_⟩
  intro s hs D hH E hE w ν hν i hi μ g
  have hvalid := hE
  obtain ⟨hCI, -, -, hM, -, hL, -, -, -, -⟩ := hvalid
  obtain ⟨η,hη,hpair⟩ := restart_pair hM hL (support_step hE) i w hi ν hν
  have hνp := hν.1
  have hηp := hη.1
  have hk := markov_step hM i
  have hw := hM.2.2.2.2.2.2.1 w
  have hμp : IsProbabilityMeasure μ := by unfold μ Reference.restart; infer_instance
  let V : Run s true → Config g.Y s.n := Run.v i.succ
  let Q : Run s true → Config g.X s.n := Run.v i.castSucc
  let k : Kernel (Config g.Y s.n) (Config g.X s.n) := stepKernel E i
  let η' : Measure (Config g.Y s.n) := η
  have : IsProbabilityMeasure η' := hηp
  have : IsMarkovKernel k := hk
  have hV : Measurable V := (measurable_pi_apply _).comp measurable_fst.snd
  have hQ : Measurable Q := (measurable_pi_apply _).comp measurable_fst.snd
  have heq : μ.map (fun z => (V z,Q z)) = η' ⊗ₘ k := hpair
  have hcoarse : μ.map V = η' := by
    have h := congrArg Measure.fst heq
    rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst (hV.prodMk hQ)] at h
    exact h
  let db := bondLp true i.succ hs μ p
  have hdb : 0 ≤ db := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
  have hbond (e : Bond g.coarse) :
      MemLp (fun z => chord (V z) e) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => chord (V z) e) ≤ db := by
    have hm : Measurable (fun z => chord (V z) e) := by unfold chord; fun_prop
    refine ⟨MemLp.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun z => ?_), ?_⟩
    · unfold chord
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans_eq (by norm_num)
    · change _ ≤ ⨆ e : Bond g.coarse, euclidLp μ p (fun z => chord (V z) e)
      exact le_ciSup (Set.finite_range (fun e : Bond g.coarse =>
        euclidLp μ p (fun z => chord (V z) e))).bddAbove e
  let K := (D.incoming true i).K
  obtain ⟨_, _, _, _, _, hpred, hrow, -, -, -⟩ := hCI.2.2.2.2.2.2.2.2.1 true i
  have hsupp : ∀ᵐ v ∂η', v ∈ levelSupport D r.t true i.succ := ae_iff.mpr hη.2
  have hnorm' : ∀ᵐ v ∂η', ∀ x, 3/4 ≤ ‖g.predict r.φ K v x‖ :=
    hsupp.mono fun v hv => (hres s hs D E hH hE i v hv).1
  have hnorm : ∀ᵐ z ∂μ, ∀ x, 3/4 ≤ ‖g.predict r.φ K (V z) x‖ := by
    rw [← hcoarse] at hnorm'
    exact ae_of_ae_map hV.aemeasurable hnorm'
  have hLg : g.L = r.L := hCI.2.1
  have hLg' : 0 < g.L := by change 0 < s.L; have := hs.2.1; omega
  obtain ⟨htv, htb⟩ := P.moment g hLg' r.φ K hpred hrow μ p hp V hV hnorm db hdb hbond
  have htb' (e : Bond g.fine) :
      euclidLp μ p (fun z => g.T r.φ K (V z) e.1 - g.T r.φ K (V z) e.tip) ≤ db/4 := by
    refine (htb e).trans ?_
    rw [hLg, show db/4 = 1/4*db by ring]
    exact mul_le_mul_of_nonneg_right P.small hdb
  have hnoise : 0 ≤ spinNoise (D.b i.val) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hdisp := reverse_displacement hp (mul_nonneg hN.le hnoise) R.slope_nonneg hdb
    V Q hV hQ heq (fun x => R.row_mass g.coarse (g.index x))
    (φ := r.φ) (K := K) (hsupp.mono fun v hv => (hres s hs D E hH hE i v hv).2) hbond
  have hdisp' : fieldLpLe μ p (fun z x => (Q z x : Amb s.n) - g.T r.φ K (V z) x)
      (db/8 + N*spinNoise (D.b i.val)) := by
    intro x
    refine ⟨(hdisp x).1, (hdisp x).2.trans ?_⟩
    have h := mul_le_mul_of_nonneg_right R.small hdb
    linarith
  have hunit : ∀ᵐ z ∂μ, ∀ x, ‖g.T r.φ K (V z) x‖ = 1 :=
    hnorm.mono fun z hz x =>
      ConditionalTaylor.norm_hat (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hz x)))
  obtain ⟨hbb,hparent⟩ := closing_estimates hp V Q hV _ (fun x =>
    (measurable_hat_prediction r.φ K x).comp hV) hunit hdb
    hdisp' htv htb'
  have hclock := hCI.2.2.2.2.2.2.2.2.2.1
  have hb₁ := hclock.1.2.2.1 i.val i.isLt.le
  have hb₂ := hclock.1.2.2.1 (i.val+1) i.isLt
  have hrat := (hclock.1.2.2.2 i.val i.isLt).2
  have hscale := compare_spinNoise hb₁ hb₂ ((div_le_iff₀ hb₁).mp hrat)
  have hnoise' : 0 ≤ spinNoise (D.b (i.val+1 : ℕ)) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hterm := mul_le_mul_of_nonneg_left hscale hN.le
  constructor
  · unfold bondLp
    apply Real.iSup_le
    · intro e
      exact (hbb e).trans (by
        change _ ≤ db / 2 + _
        nlinarith [mul_nonneg P.positive.le hnoise'])
    · change 0 ≤ db / 2 + _
      exact add_nonneg (div_nonneg hdb (by norm_num))
        (mul_nonneg (by linarith [P.positive]) hnoise')
  · intro x
    refine ⟨(hparent x).1, (hparent x).2.trans ?_⟩
    nlinarith [mul_nonneg P.positive.le hnoise', mul_nonneg hN.le hdb,
      mul_nonneg hN.le hnoise']

end SigmaModel.CalBondStep

