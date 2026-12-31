module

public import SigmaModel.Proofs.Del.PairedReverse.Family

/-!
# Assembly of p.del.reverse
`DelPairedReverse` from `DelReverseDensity`, `DelReverseBias` and the statements
`HistoryNormalisation`, `HistoryObservationKernel` of the part Hist. P2:L3742-3846.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelPairedReverse

theorem max_family {N : ℕ} {P : ℕ → ℝ → ℝ → Prop}
    (h : ∀ k, 1 ≤ k → ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧ P k C H) :
    ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧ ∀ k, 1 ≤ k → k ≤ N →
      ∃ C' H', 0 < C' ∧ C' ≤ C ∧ H' ≤ H ∧ P k C' H' := by
  induction N with
  | zero => exact ⟨1,1,one_pos,le_rfl,fun k h1 h2 => by omega⟩
  | succ N ih =>
    obtain ⟨C,H,hC,hH,ih⟩ := ih
    obtain ⟨C₁,H₁,p1,-,h1⟩ := h (N+1) (by omega)
    refine ⟨max C C₁,max H H₁,lt_max_of_lt_left hC,hH.trans (le_max_left _ _),?_⟩
    intro k hk hk'
    rcases Nat.lt_or_ge N k with hlt | hle
    · obtain rfl : k = N+1 := by omega
      exact ⟨C₁,H₁,p1,le_max_right _ _,le_max_right _ _,h1⟩
    · obtain ⟨C',H',a0,a,b,c⟩ := ih k hk hle
      exact ⟨C',H',a0,a.trans (le_max_left _ _),b.trans (le_max_left _ _),c⟩

theorem mass_bounds {C c b : ℝ} (hc : 0 < c) (hb : 2*C/c ≤ b) :
    C*Real.exp (-c*b) ≤ 1/2 := by
  have h1 : c*b ≤ Real.exp (c*b) := (by linarith [Real.add_one_le_exp (c*b)])
  have h2 : 2*C ≤ c*b := by rw [div_le_iff₀ hc] at hb; linarith
  rw [show -c*b = -(c*b) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem two_exp {eps b : ℝ} (heps : 0 < eps) (hb : 2/eps ≤ b) :
    2*Real.exp (b*(eps/16)) ≤ Real.exp (eps*b) := by
  have h1 : 2 ≤ eps*b := by rw [div_le_iff₀ heps] at hb; linarith
  have h2 : (2:ℝ) ≤ Real.exp (eps*b-b*(eps/16)) := by
    have := Real.add_one_le_exp (eps*b-b*(eps/16)); linarith
  calc 2*Real.exp (b*(eps/16)) ≤ Real.exp (eps*b-b*(eps/16))*Real.exp (b*(eps/16)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem diff_bias {Z : Type} [MeasurableSpace Z] {κ : Measure (Z × Z)}
    [IsProbabilityMeasure κ] {f : Z → ℂ} (hf : Measurable f) (hb : boundedTest f)
    {a b : ℂ} {C C' E X Y : ℝ} (hC : 0 < C') (hCC : 4*C' ≤ C) (hE : 0 < E)
    (ha : ‖(∫ z, f z.1 ∂κ)-a‖^2 ≤ C'*E*X) (hb' : ‖(∫ z, f z.2 ∂κ)-b‖^2 ≤ C'*E*Y) :
    ‖a-b-∫ z, (f z.1-f z.2) ∂κ‖^2 ≤ C*E*(X+Y) := by
  obtain ⟨K,-,hK⟩ := hb
  have i1 : Integrable (fun z : Z × Z => f z.1) κ :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun z => hK _)
  have i2 : Integrable (fun z : Z × Z => f z.2) κ :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun z => hK _)
  rw [integral_sub i1 i2]
  set p := ∫ z, f z.1 ∂κ
  set q := ∫ z, f z.2 ∂κ
  have hCE : 0 < C'*E := mul_pos hC hE
  have hX : 0 ≤ X := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans ha) hCE
  have hY : 0 ≤ Y := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb') hCE
  have h1 : a-b-(p-q) = (q-b)-(p-a) := by ring
  rw [h1]
  have h2 := norm_sub_le (q-b) (p-a)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : 4*C'*E*(X+Y) ≤ C*E*(X+Y) := by gcongr
  nlinarith [sq_nonneg (‖q-b‖-‖p-a‖),mul_nonneg hCE.le hX,mul_nonneg hCE.le hY]

theorem pair_bias {X Γ : Type} [MeasurableSpace X] [MeasurableSpace Γ]
    {J : Measure (X × Γ)} {ψ : X × Γ → ℝ} {Z₀ : ℝ} (hZ : 0 < Z₀) {u₁ u₂ : X × Γ → X}
    {move : X × Γ → X × Γ} (h₁ : Measurable u₁) (h₂ : Measurable u₂) (hm : Measurable move)
    {κ : Measure (X × X)} [IsProbabilityMeasure κ]
    (hκ : κ = (J.withDensity (fun z => ENNReal.ofReal (ψ z)/ENNReal.ofReal Z₀)).map
      (fun z => (u₁ z,u₂ (move z)))) {f : X → ℂ} (hf : Measurable f) (hb : boundedTest f)
    {a b : ℂ} {C C' E x y : ℝ} (hC : 0 < C') (hCC : 4*C' ≤ C) (hE : 0 < E)
    (ha : ‖(∫ z, f (u₁ z) ∂J.withDensity (fun z => ENNReal.ofReal (ψ z/Z₀)))-a‖^2 ≤ C'*E*x)
    (hb' : ‖(∫ z, f (u₂ z) ∂(J.withDensity
      (fun z => ENNReal.ofReal (ψ z/Z₀))).map move)-b‖^2 ≤ C'*E*y) :
    ‖a-b-∫ z, (f z.1-f z.2) ∂κ‖^2 ≤ C*E*(x+y) := by
  simp only [ENNReal.ofReal_div_of_pos hZ] at ha hb'
  have hG : Measurable (fun z => (u₁ z,u₂ (move z))) := h₁.prodMk (h₂.comp hm)
  refine diff_bias hf hb hC hCC hE ?_ ?_
  · rw [hκ,integral_map (f := fun z : X × X => f z.1) hG.aemeasurable
      (hf.comp measurable_fst).aestronglyMeasurable]
    exact ha
  · rw [integral_map (f := fun z => f (u₂ z)) hm.aemeasurable
      (hf.comp h₂).aestronglyMeasurable] at hb'
    rw [hκ,integral_map (f := fun z : X × X => f z.2) hG.aemeasurable
      (hf.comp measurable_snd).aestronglyMeasurable]
    exact hb'

theorem smul_mono' {X : Type} [MeasurableSpace X] {μ : Measure X} {a b : ℝ} (h : a ≤ b) :
    ENNReal.ofReal a • μ ≤ ENNReal.ofReal b • μ := by
  refine Measure.le_iff.2 fun B _ => ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

theorem num_one {C₁ e Z C : ℝ} (hC : 0 < C₁) (he : 0 < e) (hx : C₁*e ≤ 1/2)
    (hZ : 1-C₁*e ≤ Z) (hCC : 2*C₁ ≤ C) : 1/Z ≤ 1+C*e := by
  have h1 : 0 < C₁*e := mul_pos hC he
  rw [div_le_iff₀ (by linarith)]
  have h2 : 2*C₁*e ≤ C*e := mul_le_mul_of_nonneg_right hCC he.le
  nlinarith

theorem num_two {eps b Z : ℝ} (heps : 0 < eps) (hb : 2/eps ≤ b) (hZ : 1/2 ≤ Z) :
    Real.exp (b*(eps/16))/Z ≤ Real.exp (eps*b) := by
  rw [div_le_iff₀ (by linarith)]
  have h1 := two_exp heps hb
  have h2 := Real.exp_pos (eps*b)
  nlinarith

theorem proof_of (hN : HistoryNormalisation.Stmt)
    (hO : HistoryObservationKernel.Stmt) (hD : DelReverseDensity.Stmt)
    (hB : DelReverseBias.Stmt) : DelPairedReverse.Stmt := by
  intro L hL tests ht c B a csp M' power Cc ac Ch ch vh agr Cmove cDrop cPath αHist Ctail ctail
    atail M Ader j s₀ Pmove hc hB' ha hcsp hac hch hvh hagr hCm hcD hcP hα hCt hct hat
  obtain ⟨C₀,Ccut,t₀,hs₀,hC₀,hCcut,ht₀,htτ,hD⟩ := hD L hL tests ht c B a csp M' power Cc ac Ch
    ch vh agr Cmove cDrop cPath αHist Ctail ctail atail M Ader j s₀ Pmove hc hB' ha hcsp hac hch
    hvh hagr hCm hcD hcP hα hCt hct hat
  obtain ⟨u₀,c₀,hu₀,hc₀,hB⟩ := hB L hL tests ht c B a csp M' power Cc ac Ch ch vh Cmove cDrop
    cPath αHist Ctail ctail atail M Ader j s₀ Pmove hc hB' ha hcsp hac hch hvh hCm hcD hcP hα
    hCt hct hat
  obtain ⟨χ⟩ := cut_profile
  refine ⟨u₀,c₀,C₀,t₀,hu₀,hc₀,hC₀,ht₀,htτ,?_⟩
  intro u cDel hu huu hcd hcdc eps acc heps heps1 hacc hacct radius
  obtain ⟨C₁,c₁,H₁,hC₁,hc₁,hH₁,hD⟩ := hD χ eps acc heps heps1 hacc hacct radius
  -- the widths are bounded in terms of the radius
  let wid : ℕ → ℕ := fun k => Nat.ceil (C₀*(1+Real.log ((2+(k : ℝ))/(eps*acc))))
  have hea : 0 < eps*acc := mul_pos heps hacc
  have hwid : ∀ k m, k ≤ m → wid k ≤ wid m := by
    intro k m hkm
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    have h1 : (k:ℝ) ≤ m := by exact_mod_cast hkm
    have := Real.log_le_log (x := (2+(k:ℝ))/(eps*acc)) (y := (2+(m:ℝ))/(eps*acc))
      (by positivity) (by gcongr)
    linarith
  let Na := (2*radius+1)^2
  let rad := radius+2*wid Na
  let N := (2*rad+1)^2
  let vv : ℕ → ℝ := fun k => min (acc/2) (eps/(Ccut*k))
  have hvv : ∀ k, 1 ≤ k → 0 < vv k := by
    intro k hk
    have : (0:ℝ) < k := by exact_mod_cast hk
    exact lt_min (by linarith) (by positivity)
  obtain ⟨C₂,H₂,hC₂,hH₂,hB⟩ := max_family (N := N) (fun k hk =>
    hB u cDel hu huu hcd hcdc χ eps (vv k) heps heps1 (hvv k hk) rad)
  refine ⟨max (2*C₁) (4*C₂),c₁,max (max H₁ H₂) (max (2*C₁/c₁) (2/eps)),
    lt_max_of_lt_left (by linarith),hc₁,hH₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro g hg _ D p θ alloc h1 h2 hH h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 Sstar h15 h16
    o A W hoA hAW w revLaw
  have HH₁ : H₁ ≤ D.b := (le_max_left _ _).trans ((le_max_left _ _).trans hH)
  have HH₂ : H₂ ≤ D.b := (le_max_right _ _).trans ((le_max_left _ _).trans hH)
  have HH₃ : 2*C₁/c₁ ≤ D.b := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have HH₄ : 2/eps ≤ D.b := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hb1 : 1 ≤ D.b := hH₁.trans HH₁
  obtain ⟨T,hTm,hT⟩ := hD g hg D p θ alloc h1 h2 HH₁ h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    Sstar h15 h16 o A W hoA hAW
  -- the sets
  have hA : A ⊆ Compact.ball o radius := Finset.subset_union_left.trans hAW
  have hWb : W ⊆ Compact.ball o radius := Finset.subset_union_right.trans hAW
  have hcardA : A.card ≤ Na := (Finset.card_le_card hA).trans (card_ball o radius)
  have hw : w ≤ wid Na := hwid _ _ hcardA
  have hsw : s₀ ≤ w := by
    have hlog : 0 ≤ Real.log ((2+(A.card:ℝ))/(eps*acc)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hea]
      have h17 : acc < 1 := by
        have := ht.2.2.2.2.2.1
        linarith
      have : eps*acc ≤ 1*1 := mul_le_mul heps1.le h17.le hacc.le zero_le_one
      have : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
      linarith
    have : (s₀:ℝ) ≤ C₀*(1+Real.log ((2+(A.card:ℝ))/(eps*acc))) := by nlinarith
    have h18 := this.trans (Nat.le_ceil _)
    exact Nat.cast_le.1 h18
  let P₀ := Compact.neighbourhood A w
  let P₁ := Compact.neighbourhood A (2*w)
  let F := P₁ ∪ W
  have s1 : A ⊆ P₀ := self_nbhd A w
  have s2 : P₀ ⊆ F := (nbhd_mono A (by omega)).trans Finset.subset_union_left
  have s3 : Compact.neighbourhood P₀ s₀ ⊆ F :=
    ((nbhd_nbhd A w s₀).trans (nbhd_mono A (by omega))).trans Finset.subset_union_left
  have s4 : P₁ ⊆ Compact.ball o rad := (nbhd_ball hA).trans (ball_mono (by omega))
  have s5 : F ⊆ Compact.ball o rad :=
    Finset.union_subset s4 (hWb.trans (ball_mono (by omega)))
  have hk1 : 1 ≤ P₁.card := Finset.card_pos.2 ⟨o,self_nbhd A _ hoA⟩
  have hkN : P₁.card ≤ N := (Finset.card_le_card s4).trans (card_ball o rad)
  obtain ⟨C',H',hC0,hC',hH',hB⟩ := hB P₁.card hk1 hkN
  have hB := hB g hg D p θ alloc h1 h2 (hH'.trans HH₂) h3 h4 h5 h7 h8 h9 h10 h11 h12 h13 h14
    Sstar h15 h16 o A P₀ F hoA s1 s2 s5 s3
  -- one step
  have hτ : 0 < tests.τ := ht.2.2.2.2.1
  have hsm := centres_smooth hτ h15.2.1
  have F₀ : StepFacts D p := by
    refine stepFacts (alloc := alloc) hN hO D p hCm hcD hcP h5.2.1 h5.1 h2 h7 h5.1.1
      ?_ ?_ h8 h9 ?_ h13 h14 ?_
    · rw [h1]; exact h3
    · rw [h1]; exact h4
    · rw [h1]; exact h11
    · rw [h1]; exact hsm
  have hcont := h16.1
  obtain ⟨κ,hκ,key⟩ := paired_kernel F₀ (by rw [h1]; exact hτ) hcont A F (vv P₁.card) χ T hTm
  refine ⟨κ,hκ,?_⟩
  intro V V' hE hE' hag
  have hV : V ∈ chart D.tests.τ := by rw [h1]; exact chart_of_Ecut ht h4.2.1 hE
  have hV' : V' ∈ chart D.tests.τ := by rw [h1]; exact chart_of_Ecut ht h4.2.1 hE'
  obtain ⟨⟨a₀,tr⟩,hZ₀,hZ₁,hmin,hclose⟩ := hT V V' hE hE' hag
  have hx := mass_bounds hc₁ HH₃
  have hZ₀' := hmin.trans (min_le_left _ _)
  have hZ₁' := hmin.trans (min_le_right _ _)
  have q₀ : (1/2:ℝ) ≤ ∫ z, DelJointCut p F (Sstar V) χ (vv P₁.card) z ∂DelJointDraw D p V := by
    refine le_trans ?_ hZ₀'; linarith
  have q₁ : (1/2:ℝ) ≤ ∫ z, DelJointCut p F (Sstar V) χ (vv P₁.card) ((T V V').symm z.1,z.2)
      ∂DelJointDraw D p V' := by
    refine le_trans ?_ hZ₁'; linarith
  have hκV := key V V' hV hV' hag (by linarith)
  have hE1 : Ecut D.tests.rate V < 8*D.tests.T := by rw [h1]; exact hE
  obtain ⟨r1,r2,r3⟩ := paired_pair F₀ (by linarith) h11.1 (acc := acc)
    Finset.subset_union_right hV hV' hE1 tr rfl rfl q₀ q₁ hclose _ rfl _ hκV
  refine ⟨r1,r2.trans ?_,r3.trans ?_,?_⟩
  · exact smul_mono' (num_one hC₁ (Real.exp_pos _) (by linarith) hZ₀' (le_max_left _ _))
  · exact smul_mono' (num_two heps HH₄ (by linarith))
  · intro f hf hfb hfs
    have hbias := hB V V' hE hE' hag (T V V') a₀ tr q₀ q₁ f hf hfb hfs
    have hpos : 0 < ∫ z, DelJointCut p F (Sstar V) χ (vv P₁.card) z ∂DelJointDraw D p V := by
      linarith
    have hXm : ∀ U : Config g.Y 3, Measurable (fun z : Config g.X 3 × p.Collection =>
        (Collection.undo z.2 (z.1,U)).1) := fun U =>
      F₀.undoM.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hmove : Measurable (fun z : Config g.X 3 × p.Collection => (T V V' z.1,z.2)) :=
      (tr.1.comp measurable_fst).prodMk measurable_snd
    exact pair_bias hpos (hXm V) (hXm V') hmove hκV hf hfb hC0
      ((mul_le_mul_of_nonneg_left hC' (by norm_num)).trans (le_max_right _ _))
      (Real.exp_pos _) hbias.1 hbias.2

end SigmaModel.DelPairedReverse
