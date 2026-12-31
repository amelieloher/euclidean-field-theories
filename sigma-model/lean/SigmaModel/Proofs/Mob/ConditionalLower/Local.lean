module

public import SigmaModel.Proofs.Mob.ConditionalLower.Graph
public import SigmaModel.Proofs.Mob.ConditionalLower.Smooth
public import SigmaModel.Proofs.Mob.ConditionalLower.Profiles
public import SigmaModel.Proofs.FormCalc.Score.Scaling
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-! The pointwise conditional response estimate at L5598–L5631. -/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel.MobLower

open FormCalc Bg

private theorem score_scale {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (U : FormSp ℂ ν 1) (S : FormSp ℂ ν 0) {t d z M : ℝ} (ht : 0 < t) (hz : 0 < z)
    (hS : GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) U S)
    (hs : RCLike.re ⟪S,(minPair (extGraph ℂ ν (fun _ => d) 0) S).fst⟫_ℂ /
      (z*t) ≤ M) :
    let c := (Real.sqrt t)⁻¹
    let V := ((c : ℝ) : ℂ) • mobProjectGradient ν U
    let S' := ((c : ℝ) : ℂ) • S
    GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) V S' ∧
    RCLike.re ⟪S',(minPair (extGraph ℂ ν (fun _ => d) 0) S').fst⟫_ℂ ≤ z*M := by
  dsimp only
  refine ⟨adjoint_smul _ (project_adjoint U S hS) _, ?_⟩
  rw [minPair_smul, WithLp.smul_fst]
  let P := (minPair (extGraph ℂ ν (fun _ => d) 0) S).fst
  have he' := real_inner_re_scale S P (Real.sqrt t)⁻¹ (Real.sqrt t)⁻¹
  change RCLike.re ⟪((Real.sqrt t)⁻¹ : ℝ) • S, ((Real.sqrt t)⁻¹ : ℝ) • P⟫_ℂ ≤ _
  rw [show (Real.sqrt t)⁻¹ • S = (↑((Real.sqrt t)⁻¹) : ℂ) • S from rfl,
    show (Real.sqrt t)⁻¹ • P = (↑((Real.sqrt t)⁻¹) : ℂ) • P from rfl, he']
  have h := (div_le_iff₀ (mul_pos hz ht)).mp hs
  have he : (Real.sqrt t)⁻¹*(Real.sqrt t)⁻¹ = t⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt ht.le]
  rw [he]
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq
  field_simp

private theorem sqrt_ratio {z θ : ℝ} (hz : 0 < z) (_hθ : 0 < θ) :
    Real.sqrt (z/θ) = Real.sqrt z / Real.sqrt θ :=
  Real.sqrt_div hz.le _


private theorem response_bound {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (X : Config ι n → ℂ) (hX : MemLp X 2 ν) (F₀ S : FormSp ℂ ν 0)
    (V DX DF : FormSp ℂ ν 1) (z θ α u A ε err : ℝ)
    (hz : 0 < z) (hθ : 0 < θ) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hαeq : α^2*(1+u)=1)
    (hA : 0 ≤ A) (hA4 : A ≤ 4) (hε : 0 < ε) (herr : 0 ≤ err)
    (hXg : WithLp.toLp 2 (funCls ν X, DX) ∈ extGraph ℂ ν (fun _ => 1) 0)
    (hFg : WithLp.toLp 2 (F₀, DF) ∈ extGraph ℂ ν (fun _ => 1) 0)
    (hS : GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) V S)
    (hscore : RCLike.re ⟪S,(minPair (extGraph ℂ ν
      (fun _ => ε/Real.sqrt z) 0) S).fst⟫_ℂ ≤ z*(α^2*u*A+err))
    (hV : ‖V‖^2 ≤ α^2*A+err)
    (hgrad : θ⁻¹*‖DF‖^2 ≤ α^2*A+err)
    (hval : Real.sqrt (z/θ)*‖(α : ℂ) • funCls ν X-F₀‖ ≤ err)
    (hpair : α^2*A-err ≤ (Real.sqrt θ)⁻¹*RCLike.re ⟪V,DF⟫_ℂ) :
    θ*(α^2*A-28*(err+ε)) ≤ responseMin ν X z := by
  let p := Real.sqrt z
  let q := Real.sqrt θ
  have hp : 0 < p := Real.sqrt_pos.mpr hz
  have hq : 0 < q := Real.sqrt_pos.mpr hθ
  have hp2 : p^2=z := Real.sq_sqrt hz.le
  have hq2 : q^2=θ := Real.sq_sqrt hθ.le
  let G := extGraph ℂ ν (fun _ => 1) 0
  let Gd := extGraph ℂ ν (fun _ => ε/p) 0
  have hscale : ∀ P ∈ G, WithLp.toLp 2 (P.fst, (↑(ε/p) : ℂ) • P.snd) ∈ Gd := by
    intro P hP
    have hh := ScreenDecrease.extGraph_scale (ε/p) 1 P hP
    rw [mul_one] at hh
    exact hh
  have hback : ∀ P ∈ Gd, WithLp.toLp 2 (P.fst, (ε/p)⁻¹ • P.snd) ∈ G := by
    intro P hP
    have hh := ScreenDecrease.extGraph_scale (ε/p)⁻¹ (ε/p) P hP
    rw [inv_mul_cancel₀ (div_pos hε hp).ne'] at hh
    exact hh
  obtain ⟨hhat,hM,_,_⟩ := ResponseForms.proof ι n ν X hX DX hXg z hz
  let m := minPair (extGraph ℂ ν (fun _ => p⁻¹) 0) (funCls ν X)
  have hM' : responseMin ν X z = ‖(↑p : ℂ) • m.snd‖^2 +
      p^2*‖funCls ν X-m.fst‖^2 := by
    rw [hp2]; exact hM
  have hgrad' : q⁻¹^2*‖DF‖^2 ≤ α^2*A+err := by rw [inv_pow,hq2]; exact hgrad
  have hscore' : RCLike.re ⟪S,(minPair Gd S).fst⟫_ℂ ≤ p^2*(α^2*u*A+err) := by
    rw [hp2]; exact hscore
  have hval' : (p/q)*‖(α : ℂ) • funCls ν X-F₀‖ ≤ err := by
    rw [sqrt_ratio hz hθ] at hval; exact hval
  have h := lower_from_graph G Gd V S (funCls ν X) F₀ m.fst DX DF
    ((↑p : ℂ) • m.snd) p q α u A ε err (responseMin ν X z)
    hp hq hα hα1 hαeq hA hA4 hε herr hscale hback hS hXg hFg hhat hM'
    hscore' hV hgrad' hval' hpair
  rw [hq2] at h
  exact h

private theorem wave_class_value {R n : ℕ} [NeZero R] (Q : Finset (Site R R))
    {ν : Measure (Config Q n)} [IsFiniteMeasure ν]
    (f : Site R R → ℂ) (α : ℝ) (F₀ : (Q → Amb n) → ℂ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F₀) :
    funCls ν (fun q => mobTrialWave Q (fun x => α • f x) q-F₀ (ambient q)) =
      (α : ℂ) • funCls ν (mobTrialWave Q f) - funCls ν (F₀ ∘ ambient) := by
  let Xamb : (Q → Amb n) → ℂ := fun q => ∑ x : Q, f x * (firstCoord (q x) : ℂ)
  have hXs : ContDiff ℝ (↑(⊤ : ℕ∞)) Xamb := trial_wave_smooth Q f
  have hfval : mobTrialWave (n := n) Q (fun x => α • f x) =
      fun q => (α : ℂ)*Xamb (ambient q) := by
    funext q
    unfold mobTrialWave
    dsimp only [Xamb]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change (↑α*f x)*↑(firstCoord (q x : Amb n)) = _
    simp only [ambient]
    ring
  have hc : Continuous (mobTrialWave (n := n) Q (fun x => α • f x)) := by
    rw [hfval]
    exact (hXs.continuous.comp Codifferential.continuous_ambient).const_mul _
  have h := MassAngleMoments.funCls_sub (ν := ν) hc
    (hF.continuous.comp Codifferential.continuous_ambient)
  change funCls ν (fun q => mobTrialWave Q (fun x => α • f x) q-F₀ (ambient q)) = _ at h
  rw [h, hfval]
  rw [trial_wave_class_smul Xamb hXs]
  rfl

private theorem pairing_lower (A α r s err pairerr : ℝ) (p v : ℂ) (q : ℝ)
    (hA : 0 ≤ A) (hA4 : A ≤ 4) (hrs : 0 ≤ 28*r/s)
    (hp : α^2-28*r/s ≤ p.re) (he : pairerr+112*r/s ≤ err)
    (hpair : ‖(↑q : ℂ)*v-(↑A : ℂ)*p‖ ≤ pairerr) :
    α^2*A-err ≤ q*v.re := by
  have hh := (Complex.abs_re_le_norm _).trans hpair
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hh
  have hl := (abs_le.mp hh).1
  have hm := mul_le_mul_of_nonneg_left hp hA
  have hh' := mul_le_mul_of_nonneg_right hA4 hrs
  have he' : 112*r/s = 4*(28*r/s) := by ring
  rw [he'] at he
  nlinarith

theorem local_lower {R n : ℕ} [NeZero R] (hn : 3 ≤ n) (β r B : ℝ)
    (hβ : 0 < β) (hr : 1 ≤ r) (hB : 1 < B)
    (a k : Site R R) (s : ℕ) (hs : 0 < s) (η : Config (Site R R) n)
    (ζ : ℝ → ℝ) (F₀ : (square a s → Amb n) → ℂ)
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F₀) (err pairerr : ℝ) (herr : 0 ≤ err) :
    let Q := square a s
    let ν := condLaw β Q η
    let z := β/r^2
    let t := B/β
    let θ := mobilityScale n β B
    let ε := mobEpsilon B
    let u := r^2*torusSymbol k
    let α := (Real.sqrt (1+u))⁻¹
    let e := mobRightDir a s η
    let Rot := mobTrialRotation e
    let A := ‖Matrix.toEuclideanLin Rot e‖^2
    let b := fun x => (α*mobWaveCutoff ζ a s r x : ℝ) • mobWaveProfile k s x
    let c := fun x => α • mobWaveProfile k s x
    let V := mobTrialProjected β t Q η Rot b
    let DF := mobTrialGradient ν F₀
    let U := boxCls β Q (rotArr b fun _ => Rot) η
    (∑ x ∈ Q, ‖b x‖^2) ≤ α^2 →
    (∑ x ∈ Q, ‖c x‖^2) = α^2 →
    α^2-28*r/s ≤ (∑ x ∈ Q, conj (b x)*c x).re →
    pairerr+112*r/s ≤ err →
    Real.sqrt (z/θ)*‖funCls ν (fun q => mobTrialWave Q c q-F₀ (ambient q))‖ ≤ err →
    |θ⁻¹*‖DF‖^2-A*(∑ x ∈ Q, ‖c x‖^2)| ≤ err →
    ‖V‖^2 ≤ A*(∑ x ∈ Q, ‖b x‖^2)+err →
    ‖((Real.sqrt θ)⁻¹ : ℂ)*⟪V,DF⟫_ℂ -
      (A : ℂ)*∑ x ∈ Q, conj (b x)*c x‖ ≤ pairerr →
    (∃ S : FormSp ℂ ν 0, GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) U S ∧
      RCLike.re ⟪S,(minPair (extGraph ℂ ν (fun _ => r*ε/Real.sqrt β) 0) S).fst⟫_ℂ /
        (z*t) ≤ α^2*u*A+err) →
    θ*(A/(1+u)-28*(err+ε)) ≤ responseMin ν (mobTrialWave Q (mobWaveProfile k s)) z := by
  intro Q ν z t θ ε u α e Rot A b c V DF U hb hc hbc hperr hval hgrad hV hpair hscore
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw (by omega : 0 < n) β Q η
  have hr0 : 0 < r := by linarith
  have hB0 : 0 < B := by linarith
  have ht : 0 < t := div_pos hB0 hβ
  have hz : 0 < z := div_pos hβ (sq_pos_of_pos hr0)
  have hθ : 0 < θ := Real.rpow_pos_of_pos ht _
  have hε : 0 < ε := Real.rpow_pos_of_pos hB0 _
  have hu : 0 ≤ u := by dsimp [u, torusSymbol]; positivity
  obtain ⟨hα,hα1,hαeq,_⟩ := wave_alpha hu
  have hA : 0 ≤ A := sq_nonneg _
  have hA4 : A ≤ 4 := rotation_sq_le a s η
  have hd : ε/Real.sqrt z = r*ε/Real.sqrt β := by
    dsimp only [z]
    rw [Real.sqrt_div hβ.le, Real.sqrt_sq hr0.le]
    field_simp
  obtain ⟨S,hS,hSc⟩ := hscore
  obtain ⟨hVS,hSc'⟩ := score_scale U S ht hz hS hSc
  let S' := (↑((Real.sqrt t)⁻¹) : ℂ) • S
  have hVS' : GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) V S' := by
    dsimp only [V, mobTrialProjected]
    rw [← Complex.ofReal_inv]
    exact hVS
  have hscore' : RCLike.re ⟪S',(minPair (extGraph ℂ ν
      (fun _ => ε/Real.sqrt z) 0) S').fst⟫_ℂ ≤ z*(α^2*u*A+err) := by
    simp only [hd]
    exact hSc'
  let Xamb : (Q → Amb n) → ℂ := fun q =>
    ∑ x : Q, mobWaveProfile k s x * (firstCoord (q x) : ℂ)
  have hXs : ContDiff ℝ (↑(⊤ : ℕ∞)) Xamb := trial_wave_smooth Q _
  let X := mobTrialWave (n := n) Q (mobWaveProfile k s)
  have hXcont : Continuous X := hXs.continuous.comp Codifferential.continuous_ambient
  let DX := mobTrialGradient ν Xamb
  have hXgraph : WithLp.toLp 2 (funCls ν X,DX) ∈ extGraph ℂ ν (fun _ => 1) 0 :=
    scalar_graph Xamb hXs
  have hFgraph : WithLp.toLp 2 (funCls ν (F₀ ∘ ambient),DF) ∈
      extGraph ℂ ν (fun _ => 1) 0 := scalar_graph F₀ hF
  have hval' : Real.sqrt (z/θ)*‖(α : ℂ) • funCls ν X-funCls ν (F₀ ∘ ambient)‖ ≤ err := by
    have he := wave_class_value (ν := ν) Q (mobWaveProfile k s) α F₀ hF
    rw [← he]
    exact hval
  have hgrad' : θ⁻¹*‖DF‖^2 ≤ α^2*A+err := by
    rw [hc] at hgrad
    linarith [(abs_le.mp hgrad).2]
  have hV' : ‖V‖^2 ≤ α^2*A+err := by
    nlinarith only [hV, mul_le_mul_of_nonneg_left hb hA]
  have hpair' : α^2*A-err ≤ (Real.sqrt θ)⁻¹*RCLike.re ⟪V,DF⟫_ℂ := by
    rw [← Complex.ofReal_inv] at hpair
    exact pairing_lower A α r s err pairerr _ _ _ hA hA4 (by positivity) hbc hperr hpair
  have h := response_bound X (MassAngleMoments.continuous_memLp X hXcont)
    (funCls ν (F₀ ∘ ambient)) S' V DX DF z θ α u A ε err hz hθ hα.le hα1 hαeq hA hA4
    hε herr hXgraph hFgraph hVS' hscore' hV' hgrad' hval' hpair'
  have hαsq : α^2=1/(1+u) := by
    apply (eq_div_iff (by linarith : 1+u ≠ 0)).mpr
    exact hαeq
  rw [hαsq] at h
  convert h using 1
  ring

end SigmaModel.MobLower
