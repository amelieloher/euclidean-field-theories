module

public import SigmaModel.Proofs.Exp.IntegralBase.TransferPrep
public import SigmaModel.Proofs.Exp.IntegralBase.Moments

/-! Derivatives of the localised integrand for SelectionIntegralBase, L1509–L1514. -/

public section

namespace SigmaModel.IntegralBase

open Classical Filter Set
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) (base : Config G' n) (choice : G' → Option Lattice)
    (a b : ℝ)


open Classical in
@[expose] noncomputable def localPull {j : ℕ} (A : Fin j → G' → Skew n)
    (V : Config G' n) (q : Config G n) (z : Fin j → ℝ) : 𝕜 :=
  localIntegrand X C base choice a b (rotateSpins A z V)
    (X.moveInput (physicalSites X (X.selections.support C) C ∪
      X.fixed (X.selections.support C) (StepOn.patternOf C)) A z q)

open Classical in
@[expose] noncomputable def markedAmplitude (K : ℝ) : ℝ :=
  Real.exp (-X.p^2/K * ((StepOn.patternOf C)).card)

open Classical in
@[expose] noncomputable def fixedAct : Finset (EdgeOf G) :=
  (X.edges (X.selections.support C)).filter fun e => StepLabel.fineMark e true ∈ C

variable (hbase : X.selections.IsBase C)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    {D Kmark : ℝ}
    (hcut : ∀ s, CutoffJets X s D)
    {w : TermKind → G' → Finset G' → ℝ}
    (hw : ∀ κ, X.KindBound r κ (w κ))
    (hKc : 0 < X.Kc) (hW : 0 < X.W)
    (hr : r ≤ 8) (hchoice : ∀ Y k, choice Y = some k → k ∈ X.g.block)
    (hmark : ∀ V q, (∀ f ∈ (X.selections.graph X.T' C), ‖X.T'.diff V f‖ < 4*X.u') →
      JetAt 8 X.u' (fun W => X.marked ⟨X.selections.support C,StepOn.patternOf C,W,q⟩
        (fixedAct X C) choice) V
        (markedAmplitude X C Kmark))

include hg hc havg hM hR hu hmask hsym hF hK hchoice in
private theorem local_read : ∀ V, DependsOn (X.integrand (X.selections.support C) C V choice)
    ((readSites X (X.selections.support C) C ∪
      X.fixed (X.selections.support C) (StepOn.patternOf C) : Finset G) : Set G) := by
  classical
  exact fun V => integrand_input_local X hg hc havg hM hR hu hmask hsym hF hK
    (X.selections.support C) C
    (fun l hl y hy => Finset.mem_biUnion.mpr ⟨l,hl,hy⟩) choice hchoice V

include hbase hg hc havg hM hR hu hmask hsym hF hK hcut hw hKc hr hchoice hmark in
private theorem moving_smooth_on_graph (V : Config G' n) (q : Config G n)
    (hV : ∀ f ∈ (X.selections.graph X.T' C), ‖X.T'.diff V f‖ < 4*X.u')
    {j : ℕ} (A : Fin j → G' → Skew n) :
    let s : StepState n G G' := ⟨(X.selections.support C),(StepOn.patternOf C),V,q⟩
    ContDiffAt ℝ r (fun z => X.integrand (X.selections.support C) C (rotateSpins A z V) choice
      (X.moveInput (heldSites X s C) A z q)) 0 := by
  intro s
  obtain ⟨_,_,hno,hgood⟩ := base_state_good X hbase hV q
  exact moving_integrand_smooth X s C hg hc havg hM hR hu hmask rfl
    (fun l hl => (hgood l hl).1) hsym hF hK (hcut s) hw hno hKc
    (fun l hl => (hgood l hl).2) (fixedAct X C) choice hchoice _
    (hmark V q hV) hr A

include hbase hg hc havg hM hR hu hmask hsym hF hK hcut hw hKc hW hr hchoice hmark in
omit hW in
theorem localPull_smooth (hab : a < b) (hb : 0 < b) (hb' : b < (4*X.u')^2)
    (hu' : 0 < X.u') (V : Config G' n) (q : Config G n)
    {j : ℕ} (A : Fin j → G' → Skew n) :
    ContDiffAt ℝ r (localPull X C base choice a b A V q) 0 := by
  let W := freezeConfig (X.selections.support C) base V
  let A' := freezeDirections (X.selections.support C) A
  let s : StepState n G G' := ⟨(X.selections.support C),(StepOn.patternOf C),W,q⟩
  have he := localIntegrand_motion X C base choice a b hg hc
    (local_read X C choice hg hc havg hM hR hu hmask hsym hF hK hchoice) V q A
  change ContDiffAt ℝ r (fun z => localIntegrand X C base choice a b (rotateSpins A z V)
    (X.moveInput (physicalSites X (X.selections.support C) C ∪
      X.fixed (X.selections.support C) (StepOn.patternOf C)) A z q)) 0
  rw [he]
  by_cases hV : ∀ f ∈ (X.selections.graph X.T' C), ‖X.T'.diff W f‖ < 4*X.u'
  · obtain ⟨_,_,hgb⟩ := guard_bound (n := n) X.T' (X.selections.graph X.T' C) hab hb r
    exact (cast_deriv (𝕜 := 𝕜) (hgb W j A').1).1.mul
      (moving_smooth_on_graph X C choice hbase hg hc havg hM hR hu hmask hsym hF hK
        hcut hw hKc hr hchoice hmark W q hV A')
  · push Not at hV
    obtain ⟨f,hf,hf'⟩ := hV
    have hh : b < ‖X.T'.diff W f‖^2 := hb'.trans_le
      ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hf')
    have hgerm := guard_zero_germ X.T' (X.selections.graph X.T' C) hab W f hf hh A'
    apply (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq
    filter_upwards [hgerm] with z hz
    simp [W,A',hz]

open Classical in
@[expose] noncomputable def jetScale (D : ℝ) : ℝ :=
  9 + C.card * (D+4) * 9 * ((X.free (X.selections.support C) (StepOn.patternOf C)).card+1)

variable {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hpow : ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      (f : U → 𝕜) (x : U) (p : Fin 3) (v d : ℝ), 0 ≤ v → v ≤ 1 → 0 ≤ d →
      ContDiffAt ℝ r f x →
      (∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ v * d ^ j) →
      ContDiffAt ℝ r (StepOn.powerPart p ∘ f) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
        (C₀ * v ^ (p.val + 1)) * (4 * d) ^ j)
    (hw' : ∀ κ o P, w κ o P ≤ 1)
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hN : ∀ P J, 0 ≤ N P J)
    (hN' : ∀ P J q, ‖X.K P J q‖ ≤ N P J)

include hbase hg hc havg hM hR hu hmask hsym hF hK hcut hw hKc hW hr hchoice hmark
  hC₀ hpow hw' hN hN' in
theorem moving_bound_on_graph (V : Config G' n) (q : Config G n)
    (hV : ∀ f ∈ (X.selections.graph X.T' C), ‖X.T'.diff V f‖ < 4*X.u')
    {j : ℕ} (hj : j ≤ r) (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) :
    let s : StepState n G G' := ⟨(X.selections.support C),(StepOn.patternOf C),V,q⟩
    let f := fun z => X.integrand (X.selections.support C) C (rotateSpins A z V) choice
      (X.moveInput (heldSites X s C) A z q)
    ContDiffAt ℝ r f 0 ∧ ∀ k ≤ r, ‖iteratedFDeriv ℝ k f 0‖ ≤
      (markedAmplitude X C Kmark * ∏ l ∈ C, factorEnvelope X s C₀ w N l) *
      (jetScale X C D)^k := by
  intro s f
  obtain ⟨_,_,hno,hgood⟩ := base_state_good X hbase hV q
  have h := moving_integrand_jets X s C hg hc havg hM hR hu hmask rfl
    (fun l hl => (hgood l hl).1) hsym hF hK (hcut s) hw hno hKc hr
    hC₀ hpow hw' hN hN' hW (fun l hl => (hgood l hl).2) (fixedAct X C)
    choice hchoice (Real.exp_pos _).le (hmark V q hV) A hA
  refine ⟨h.1,fun k hk => (h.2 k hk).trans ?_⟩
  have hD := (hcut s).one_le
  have hj' : (j : ℝ) ≤ 8 := by exact_mod_cast hj.trans hr
  have hnonneg : 0 ≤ markedAmplitude X C Kmark * ∏ l ∈ C, factorEnvelope X s C₀ w N l :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun l _ =>
      factorEnvelope_nonneg X s (zero_le_one.trans hC₀) (fun κ => (hw κ).nonneg) hN l)
  apply mul_le_mul_of_nonneg_left _ hnonneg
  apply pow_le_pow_left₀ (by positivity)
  dsimp [jetScale,s]
  calc
    _ ≤ 9 + (C.card : ℝ) * ((D+4)*9*((X.free (X.selections.support C)
          (StepOn.patternOf C)).card+1)) := by gcongr <;> linarith
    _ = _ := by ring

include hbase hg hc havg hM hR hu hmask hsym hF hK hcut hw hKc hW hr hchoice hmark
  hC₀ hpow hw' hN hN' in
theorem localPull_at_short (V : Config G' n) (hab : a < b)
    (hV : ∀ f ∈ (X.selections.graph X.T' C), ‖X.T'.diff V f‖ < 4*X.u')
    (ha : ∀ f ∈ (X.selections.graph X.T' C), ‖X.T'.diff V f‖^2 < a) (hu' : 0 < X.u')
    (q : Config G n) {j : ℕ} (hj : j ≤ r) (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) :
    ‖iteratedFDeriv ℝ j (localPull X C base choice a b A V q) 0
      (fun i => Pi.single i 1)‖ ≤
        (markedAmplitude X C Kmark *
          ∏ l ∈ C, factorEnvelope X ⟨X.selections.support C,StepOn.patternOf C,
            freezeConfig (X.selections.support C) base V,q⟩ C₀ w N l) * (jetScale X C D)^8 := by
  let W := freezeConfig (X.selections.support C) base V
  let A' := freezeDirections (X.selections.support C) A
  let s : StepState n G G' := ⟨(X.selections.support C),(StepOn.patternOf C),W,q⟩
  have he := localIntegrand_motion X C base choice a b hg hc
    (local_read X C choice hg hc havg hM hR hu hmask hsym hF hK hchoice) V q A
  change ‖iteratedFDeriv ℝ j (fun z => localIntegrand X C base choice a b
    (rotateSpins A z V)
    (X.moveInput (physicalSites X (X.selections.support C) C ∪
      X.fixed (X.selections.support C) (StepOn.patternOf C)) A z q)) 0
      (fun i => Pi.single i 1)‖ ≤ _
  rw [he]
  have hVW (f) (hf : f ∈ X.selections.graph X.T' C) := freeze_graph_diff X C base V f hf
  have haW (f : EdgeOf G') (hf : f ∈ X.selections.graph X.T' C) : ‖X.T'.diff W f‖^2 < a := by
    rw [hVW f hf]
    exact ha f hf
  have hVW' (f : EdgeOf G') (hf : f ∈ X.selections.graph X.T' C) : ‖X.T'.diff W f‖ < 4*X.u' := by
    rw [hVW f hf]
    exact hV f hf
  have hgerm := guard_one_germ X.T' (X.selections.graph X.T' C) hab W haW A'
  have hfun : (fun z => (graphGuard X.T' (X.selections.graph X.T' C) a b
      (rotateSpins A' z W) : 𝕜) *
    X.integrand (X.selections.support C) C (rotateSpins A' z W) choice
      (X.moveInput (heldSites X s C) A' z q)) =ᶠ[nhds 0]
      fun z => X.integrand (X.selections.support C) C (rotateSpins A' z W) choice
      (X.moveInput (heldSites X s C) A' z q) := by
    filter_upwards [hgerm] with z hz
    simp [hz]
  rw [(hfun.iteratedFDeriv ℝ j).eq_of_nhds]
  have h := moving_bound_on_graph X C choice hbase hg hc havg hM hR hu hmask hsym
    hF hK hcut hw hKc hW hr hchoice hmark hC₀ hpow hw' hN hN' W q hVW' hj A'
    (freeze_unit (X.selections.support C) A hu'.le hA)
  refine ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
  have hJ : (∏ i : Fin j, ‖(Pi.single i (1 : ℝ) : Fin j → ℝ)‖) ≤ 1 := by simp [Pi.norm_single]
  have hD := (hcut s).one_le
  have hscale : 1 ≤ jetScale X C D := by
    dsimp [jetScale]
    exact (by norm_num : (1 : ℝ) ≤ 9).trans (le_add_of_nonneg_right (by positivity))
  have hnonneg : 0 ≤ markedAmplitude X C Kmark * ∏ l ∈ C, factorEnvelope X s C₀ w N l :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun l _ =>
      factorEnvelope_nonneg X s (zero_le_one.trans hC₀) (fun κ => (hw κ).nonneg) hN l)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun z => X.integrand (X.selections.support C) C
        (rotateSpins A' z W) choice
        (X.moveInput (heldSites X s C) A' z q)) 0‖ := mul_le_of_le_one_right (norm_nonneg _) hJ
    _ ≤ _ := (h.2 j hj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hscale (hj.trans hr)) hnonneg)

include hbase hg hc havg hM hR hu hmask hsym hF hK hcut hw hKc hW hr hchoice hmark
  hC₀ hpow hw' hN hN' in
theorem localPull_uniform (hab : a < b) (hb : 0 < b) (hb' : b < (4*X.u')^2)
    (hu' : 0 < X.u') (hu'' : X.u' ≤ 2) :
    ∃ M : ℝ, ∀ V q, ∀ j ≤ r, ∀ A : Fin j → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * ‖v‖) →
      ‖iteratedFDeriv ℝ j (localPull X C base choice a b A V q) 0
        (fun i => Pi.single i 1)‖ ≤ M := by
  obtain ⟨Dg,hDg,hgb⟩ := guard_bound (n := n) X.T' (X.selections.graph X.T' C) hab hb r
  let scale := Dg * 9 * (X.selections.graph X.T' C).card + jetScale X C D
  let amp := markedAmplitude X C Kmark * ∏ l ∈ C, bareEnvelope C₀ w N l
  have hamp : 0 ≤ amp := mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun l _ => bareEnvelope_nonneg (zero_le_one.trans hC₀)
      (fun κ => (hw κ).nonneg) hN l)
  refine ⟨amp * scale^8,fun V q j hj A hA => ?_⟩
  let W := freezeConfig (X.selections.support C) base V
  let A' := freezeDirections (X.selections.support C) A
  let s : StepState n G G' := ⟨(X.selections.support C),(StepOn.patternOf C),W,q⟩
  let f := fun z => X.integrand (X.selections.support C) C (rotateSpins A' z W) choice
    (X.moveInput (heldSites X s C) A' z q)
  have hD := (hcut s).one_le
  have hscale : 1 ≤ scale := by
    dsimp [scale,jetScale]
    have h1 : (0 : ℝ) ≤ Dg * 9 * (X.selections.graph X.T' C).card := by positivity
    have h2 : (0 : ℝ) ≤ C.card * (D+4) * 9 *
      ((X.free (X.selections.support C) (StepOn.patternOf C)).card+1) := by positivity
    linarith
  have he := localIntegrand_motion X C base choice a b hg hc
    (local_read X C choice hg hc havg hM hR hu hmask hsym hF hK hchoice) V q A
  change ‖iteratedFDeriv ℝ j (fun z => localIntegrand X C base choice a b
    (rotateSpins A z V) (X.moveInput (physicalSites X (X.selections.support C) C ∪
      X.fixed (X.selections.support C) (StepOn.patternOf C)) A z q)) 0
      (fun i => Pi.single i 1)‖ ≤ _
  rw [he]
  by_cases hV : ∀ l ∈ (X.selections.graph X.T' C), ‖X.T'.diff W l‖ < 4*X.u'
  · have hA' := freeze_unit (X.selections.support C) A hu'.le hA
    obtain ⟨hs,hh⟩ := moving_bound_on_graph X C choice hbase hg hc havg hM hR hu hmask hsym
      hF hK hcut hw hKc hW hr hchoice hmark hC₀ hpow hw' hN hN' W q hV hj A' hA'
    obtain ⟨hgs,hgb'⟩ := hgb W j A'
    obtain ⟨hgc,hgcb⟩ := cast_deriv (𝕜 := 𝕜) hgs
    have hb' (k : ℕ) (hk : k ≤ r) :
        ‖iteratedFDeriv ℝ k (fun z => (graphGuard X.T' (X.selections.graph X.T' C) a b
          (rotateSpins A' z W) : 𝕜)) 0‖ ≤
          1 * (Dg * 9 * (X.selections.graph X.T' C).card)^k := by
      rw [hgcb k hk,one_mul]
      refine (hgb' (fun i y v => (hA' i y v).trans
        (mul_le_mul_of_nonneg_right hu'' (norm_nonneg _))) k hk).trans ?_
      apply pow_le_pow_left₀ (by positivity)
      have hj' : (j : ℝ) ≤ 8 := by exact_mod_cast hj.trans hr
      gcongr; linarith
    have hf (k : ℕ) (hk : k ≤ r) : ‖iteratedFDeriv ℝ k f 0‖ ≤ amp * (jetScale X C D)^k := by
      refine (hh k hk).trans ?_
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by dsimp [jetScale]; positivity) _)
      dsimp [amp]
      rw [envelope_product]
      split
      · exact le_rfl
      · simpa using hamp
    obtain ⟨_,hprod⟩ := pair_deriv_bound zero_le_one hamp (by positivity)
      (by dsimp [jetScale]; positivity) hgc hs hb' hf
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hh' : (∏ i : Fin j, ‖(Pi.single i (1 : ℝ) : Fin j → ℝ)‖) ≤ 1 := by simp [Pi.norm_single]
    have hbprod : ‖iteratedFDeriv ℝ j (fun z =>
        (graphGuard X.T' (X.selections.graph X.T' C) a b (rotateSpins A' z W) : 𝕜) * f z) 0‖ ≤
          amp * scale^j := by simpa only [one_mul] using hprod j hj
    exact (mul_le_of_le_one_right (norm_nonneg _) hh').trans
      (hbprod.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hscale (hj.trans hr)) hamp))
  · push Not at hV
    obtain ⟨e,he',he''⟩ := hV
    have hh : b < ‖X.T'.diff W e‖^2 := hb'.trans_le
      ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr he'')
    have hgerm := guard_zero_germ X.T' (X.selections.graph X.T' C) hab W e he' hh A'
    have hz : (fun z => (graphGuard X.T' (X.selections.graph X.T' C) a b
      (rotateSpins A' z W) : 𝕜) * f z) =ᶠ[nhds 0]
        fun _ => 0 := by
      filter_upwards [hgerm] with z hz
      simp [hz]
    have hzero := (zero_germ_bound (r := r) hz scale).2 j hj
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hnon : 0 ≤ ∏ i : Fin j, ‖(Pi.single i (1 : ℝ) : Fin j → ℝ)‖ := by positivity
    have hle := mul_le_mul_of_nonneg_right hzero hnon
    have hnon' : 0 ≤ amp * scale^8 := by positivity
    exact (hle.trans (by simpa only [zero_mul] using hnon'))

theorem envelope_freeze (V : Config G' n) (q : Config G n)
    (C₀ : ℝ) (w : TermKind → G' → Finset G' → ℝ)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (l : StepLabel G G') (hl : l ∈ C) :
    factorEnvelope X ⟨X.selections.support C,StepOn.patternOf C,
      freezeConfig (X.selections.support C) base V,q⟩ C₀ w N l =
    factorEnvelope X ⟨X.selections.support C,StepOn.patternOf C,V,q⟩ C₀ w N l := by
  have hsub : X.place l ⊆ X.selections.support C := by
    intro o ho
    apply Finset.mem_biUnion.mpr
    refine ⟨l,hl,?_⟩
    change o ∈ X.supp l
    unfold StepOn.supp
    exact wide_place_subset X.g X.T' X.M (by split <;> norm_num) _ ho
  cases l with
  | chart o =>
    have ho : o ∈ X.selections.support C := hsub (by simp [StepOn.place])
    simp only [factorEnvelope,StepOn.Fails]
    congr 1
    apply propext
    simp only [StepOn.turnSq,StepOn.parent]
    constructor <;> rintro ⟨x,hx,he,hn,ht⟩ <;> refine ⟨x,hx,he,hn,?_⟩ <;>
      simpa [he,freezeConfig,ho] using ht
  | prof a =>
    cases a with
    | inl e => rfl
    | inr Y =>
      have hY : Y ∈ X.selections.support C := hsub (by simp [StepOn.place])
      have hiff : X.Fails ⟨X.selections.support C,StepOn.patternOf C,
          freezeConfig (X.selections.support C) base V,q⟩ (.prof (.inr Y)) ↔
          X.Fails ⟨X.selections.support C,StepOn.patternOf C,V,q⟩ (.prof (.inr Y)) := by
        simp [StepOn.Fails,freezeConfig,hY]
      by_cases h : X.Fails ⟨X.selections.support C,StepOn.patternOf C,V,q⟩ (.prof (.inr Y))
      · simp only [factorEnvelope,ite_eq_left (hiff.mpr h),ite_eq_left h]
      · simp only [factorEnvelope,ite_eq_right (fun hh => h (hiff.mp hh)),ite_eq_right h]
  | old | fineMark | blockMark | term | outMark => rfl

end SigmaModel.IntegralBase












