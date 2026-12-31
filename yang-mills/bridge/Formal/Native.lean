import YM.Shoot.Race

/-!
Physical reading at an intermediate level of a native trial. In particular
the denominator is conserved, and the variance uses a probability law.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS.Native

open Filter MeasureTheory Lattice RG RG.Shoot Wilson Function
open scoped Topology ENNReal Matrix.Norms.Frobenius

variable {G : Gauge} {n c f : Side} {S : StepData c f} {β : ℝ}

/-- Strict positivity including all tag choices in the original mixture. -/
private lemma kernel_pos (h : S.patch.Branches S.kernel G) (β : ℝ)
    (U : Config G f) (V : Config G c) : 0 < S.density β U V := by
  have hn (Q : Config G c) : 0 < S.noise β Q V := by
    exact Finset.prod_pos fun _ _ => mul_pos (inv_pos.mpr (S.penaltyZ_pos _)) (Real.exp_pos _)
  have he : ∑ t, S.likelihood U t ≠ 0 := (S.chosen h U).trans_ne one_ne_zero
  obtain ⟨t,ht,ht'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  refine Finset.sum_pos' (fun s _ => mul_nonneg (S.likelihood_pos U s) (hn _).le) ?_
  exact ⟨t,ht,mul_pos ((S.likelihood_pos U t).lt_of_ne ht'.symm) (hn _)⟩

private lemma strict_push (h : S.patch.Branches S.kernel G) {F : Config G f → ℝ}
    (hi : Integrable F (prior G f)) (hp : ∀ U, 0 < F U) (V : Config G c) :
    0 < S.push β F V := by
  have he (U : Config G f) : 0 < S.density β U V • F U :=
    mul_pos (kernel_pos h _ _ _) (hp _)
  refine (integral_pos_iff_support_of_nonneg (fun U => (he U).le)
    (StepData.push_slice (S.isKernel h β) V F hi)).mpr ?_
  rw [show support (fun U => S.density β U V • F U) = Set.univ from
    Set.eq_univ_of_forall (fun U => (he U).ne')]
  simp

def mass (u : Rep G n) : ℝ := ∫ U, u.eval U ∂prior G n

def law (u : Rep G n) : Measure (Config G n) :=
  (prior G n).withDensity (fun U => ENNReal.ofReal (u.eval U/mass u))

structure Genuine (u : Rep G n) : Prop where
  bounded : Envelope u.eval
  pos : ∀ U, 0 < u.eval U
  mass_pos : 0 < mass u

variable {u : Rep G n} {a : Levels G} {R : Recipe a} {p N m : ℕ} {T : Trail a p}

theorem native (h : Competes R p N m T) (i : ℕ) (hi : m ≤ i) (hj : i ≤ N) :
    Genuine (T i) ∧ mass (T i) = partition G (a.S.side N p) (T N).beta := by
  have bounded (j : ℕ) (l : m ≤ j) (r : j ≤ N) : Envelope (T j).eval :=
    (T j).envelope (h.prices j l r).1.valid
  induction hj using Nat.decreasingInduction with
  | self =>
    have eq : mass (T N) = partition G (a.S.side N p) (T N).beta := by
      rw [mass, h.fromTop.raw]; rfl
    refine ⟨⟨bounded _ hi le_rfl, ?_, eq.symm ▸ partition_pos _⟩,eq⟩
    rw [h.fromTop.raw]
    exact bare_pos _
  | of_succ j hj ih =>
    obtain ⟨g,e⟩ := ih (by omega)
    have h' := (h.persists j hi hj).link
    have H := g.bounded.integrable (prior G _)
    have eq : mass (T j) = mass (T (j+1)) := by
      rw [mass, h', StepData.push_integral (a.transition_mass ..) _ H]
      rfl
    refine ⟨⟨bounded _ hi hj.le, ?_, eq.symm ▸ g.mass_pos⟩,eq.trans e⟩
    rw [h']
    exact strict_push (a.blocks _ _).branches H g.pos

theorem Genuine.probability (g : Genuine u) : IsProbabilityMeasure (law u) := by
  constructor
  have h := (g.bounded.integrable (prior G n)).div_const (mass u)
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal h]
  · rw [integral_div, ← mass, div_self g.mass_pos.ne', ENNReal.ofReal_one]
  exact Eventually.of_forall (fun U => (div_pos (g.pos U) g.mass_pos).le)

theorem top (h : Competes R p N m T) : law (T N) = Wilson.law G (a.S.side N p) (T N).beta := by
  unfold law mass
  rw [h.fromTop.raw]
  rfl

theorem Genuine.formula (g : Genuine u) (F : Config G n → ℝ) :
    (∫ U, F U ∂law u) = (∫ U, F U*u.eval U ∂prior G n)/mass u := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (g.bounded.meas.div_const _).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),← integral_div]
  apply integral_congr_ae
  filter_upwards with U
  rw [ENNReal.toReal_ofReal (div_pos (g.pos U) g.mass_pos).le,smul_eq_mul]
  ring

/-- Exact stochastic transfer with the fine representation's inverse noise strength. -/
theorem transfer (h : Competes R p N m T) (i : ℕ) (hi : m ≤ i) (hj : i < N)
    (F : Config G (a.S.side i p) → ℝ) (hf : Envelope F) :
    (∫ V, F V ∂law (T i)) =
    ∫ U, (∫ V, F V * (a.clock.op i p).density (T (i+1)).beta U V ∂prior G (a.S.side i p))
      ∂law (T (i+1)) := by
  let B := a.clock.op i p
  let w := T (i+1)
  obtain ⟨x,hx⟩ := native h i hi hj.le
  obtain ⟨y,hy⟩ := native h (i+1) (by omega) hj
  rw [x.formula,y.formula,hx,hy,(h.persists i hi hj).link]
  have h₀ := StepData.push_integrand (a.transition_mass i p w.beta) w.eval
    (y.bounded.integrable _)
  obtain ⟨C,hC⟩ := hf.cost
  have H := h₀.bdd_mul ((hf.meas.comp measurable_snd).aestronglyMeasurable)
    (Eventually.of_forall fun z => hC z.2)
  congr 1
  unfold StepData.push
  simp_rw [← integral_const_mul,← integral_mul_const,smul_eq_mul,mul_assoc]
  exact (integral_integral_swap (μ:=prior G _) (ν:=prior G _)
    (f:=fun U V => F V * (B.density w.beta U V*w.eval U)) H).symm

/-- Energy of the face at the origin in directions 0 and 1. -/
def face (U : Config G n) : ℝ :=
  G.price (faceValue U (0,⟨(0,1),by decide⟩))

lemma face_gauge_invariant (U : Config G n) (t : Site n → G.El) :
    face (gauge t U) = face U := by simp [face]

lemma continuous_face : Continuous (face : Config G n → ℝ) := by
  unfold face faceValue
  fun_prop

lemma price_positive (hG : G.Simple) : ∃ v : G.El, 0 < G.price v := by
  by_contra! h
  have one (u : G.El) : G.mat u = 1 := by
    have hc : G.chord u ^2 ≤ 0 := by linarith [G.chord_price u, h u]
    have hz : G.chord u = 0 := by nlinarith
    have dim : 0 < Real.sqrt G.repDim := Real.sqrt_pos.mpr (by exact_mod_cast G.dimPos)
    rw [Gauge.chord,div_eq_zero_iff] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (hz.resolve_right dim.ne'))
  obtain ⟨X,hx,Y,_,e⟩ := hG.1
  have hf : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := by
    funext t
    obtain ⟨u,hu⟩ := (show G.Generates X from hx) t
    exact hu.symm.trans (one u)
  have he : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using! hasDerivAt_exp_smul_const X (0:ℝ)
  rw [hf] at he
  have hz : X = 0 := he.unique (hasDerivAt_const _ _)
  exact e (by rw [hz,zero_mul,mul_zero,sub_self])

lemma realize (hn : 1 < n.val) (v : G.El) : ∃ U : Config G n, face U = G.price v := by
  letI : Fact (1 < n.val) := ⟨hn⟩
  have hv : (step 1 : Site n) ≠ 0 := by
    intro h
    have he : (1:Per n) = 0 := by simpa using congrFun h 1
    exact one_ne_zero he
  have id : (1:Axis) ≠ 0 := by decide
  let U : Config G n := fun b => if b.1 = 0 ∧ b.2 = 0 then v else 1
  have h : (step 0 : Site n)+step 1-step 0 = step 1 := by abel
  exact ⟨U, by simp [face,faceValue,square,travel,U,id,h,hv]⟩

def mean (u : Rep G n) : ℝ := ∫ U, face U ∂law u

def variance (u : Rep G n) : ℝ := ∫ U, (face U - mean u)^2 ∂law u

theorem Genuine.variance_pos (hG : G.Simple) (hn : 1 < n.val) (g : Genuine u) :
    0 < variance u := by
  let F : Config G n → ℝ := fun U => (face U-mean u)^2
  have H : Continuous F := (continuous_face.sub continuous_const).pow 2
  have ex : (support F).Nonempty := by
    by_cases zero : mean u = 0
    · obtain ⟨v,hv⟩ := price_positive hG
      obtain ⟨U,hU⟩ := realize (n:=n) hn v
      exact ⟨U,by simpa [mem_support,F,hU,zero] using hv.ne'⟩
    obtain ⟨U,hU⟩ := realize (n:=n) hn (1:G.El)
    simp only [Gauge.price_one] at hU
    exact ⟨U,by simp [mem_support,F,hU,zero]⟩
  have hfra : Envelope F := by
    obtain ⟨c,hc⟩ := (isCompact_range H.norm).bddAbove
    exact ⟨H.measurable,c,fun U => hc ⟨U,rfl⟩⟩
  have pos : 0 < ∫ U, F U*u.eval U ∂prior G n := by
    haveI : (prior G n).IsOpenPosMeasure := by unfold prior; infer_instance
    rw [integral_pos_iff_support_of_nonneg
      (fun U => mul_nonneg (sq_nonneg _) (g.pos U).le)
      ((hfra.mul g.bounded).integrable _), support_mul,
      show support u.eval = Set.univ from Set.eq_univ_of_forall (fun U => (g.pos U).ne'),
      Set.inter_univ]
    exact (isOpen_ne_fun H continuous_const).measure_pos _ ex
  rw [variance,g.formula]
  exact div_pos pos g.mass_pos

theorem physical (hG : G.Simple) (h : Competes R p N m T)
    (i : ℕ) (hi : m ≤ i) (hj : i ≤ N) :
    Genuine (T i) ∧ mass (T i) = partition G (a.S.side N p) (T N).beta ∧
    IsProbabilityMeasure (law (T i)) ∧ Integrable face (law (T i)) ∧
    Integrable (fun U => (face U - mean (T i))^2) (law (T i)) ∧ 0 < variance (T i) := by
  obtain ⟨g,e⟩ := native h i hi hj
  haveI := g.probability
  have hn := a.S.side_four i p
  have hp := (a.S.side i p).property
  have h4 := Nat.le_of_dvd hp hn
  refine ⟨g,e,g.probability,
    continuous_face.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    ?_,g.variance_pos hG (lt_of_lt_of_le (by decide : 1 < 4) h4)⟩
  exact ((continuous_face.sub continuous_const).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

#print axioms top
#print axioms physical
#print axioms transfer

end YM.HS.Native
