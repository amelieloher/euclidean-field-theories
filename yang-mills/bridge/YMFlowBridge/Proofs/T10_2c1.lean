/-
Uses OpenAI's YM library (Apache License 2.0), including the derivative estimates
in YM.Push.STATIONARY_UNIFORM.Calculus.
-/
import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Statements.Group
import YM.Push.STATIONARY_UNIFORM.Calculus

/-!
# Proof of T10.2(c1)

The signed path products give local smooth terms with bounds from the path budgets.
-/

namespace Bridge.T10_2c1

open YM YM.RG YM.RG.Supply YM.Wilson YM.Lattice

private theorem scale {n : ℕ} {p : Sheet (G n)} {b : Side} (F : HS.PrefixFamily p b)
    {nn v i : ℕ} {u : Rep (G n) ((F.levels nn).S.side i v)}
    {w : Rep (G n) ((F.levels nn).S.side (i + 1) v)} (hu : Coarse F nn v i u w)
    (h10 : T10_1.Stmt) {h₁ : ℝ} (h₁12 : 12 ≤ h₁) (hbar : h₁ ≤ F.bar)
    (hdbar : 3 * ((G n).slopeConstant * Real.log b.val) ≤ F.bar) :
    h₁ ≤ (F.levels nn).clock.hatBeta i ∧
      (F.levels nn).clock.hatBeta i / 4 ≤ u.beta ∧
      u.beta ≤ 3 * (F.levels nn).clock.hatBeta i := by
  let d := (G n).slopeConstant * Real.log b.val
  have hi : i ≤ nn := Nat.le_of_lt hu.lt
  have hi' : i + 1 ≤ nn := hu.lt
  have hh : (F.levels nn).clock.hatBeta i = F.bar + i * d := F.hat nn i hi
  have hh' : (F.levels nn).clock.hatBeta (i + 1) = (F.levels nn).clock.hatBeta i + d := by
    change YM.HS.H (F.levels nn) (i + 1) = _
    rw [F.hat nn (i + 1) hi', hh, Nat.cast_add, Nat.cast_one]
    dsimp only [d]
    ring
  have hlog : 0 < Real.log b.val := by
    rw [← F.block nn i hu.lt]
    exact YM.HS.step_pos (F.levels nn) i
  have hd : 0 < d := by
    dsimp only [d]
    rw [YM.HS.SU.slope n]
    positivity
  have hbelow : F.bar ≤ (F.levels nn).clock.hatBeta i := by
    rw [hh]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have hband := hu.band
  change (F.levels nn).clock.hatBeta (i + 1) / 2 ≤ w.beta ∧
    w.beta ≤ 2 * (F.levels nn).clock.hatBeta (i + 1) at hband
  rw [hh'] at hband
  have hdrift := hu.relays.drift
  rw [F.block nn i hu.lt] at hdrift
  change |w.beta - u.beta - d| ≤ _ at hdrift
  exact ⟨hbar.trans hbelow, h10.1 _ _ _ _ hd (h₁12.trans (hbar.trans hbelow))
    (hdbar.trans hbelow) hband.1 hband.2 (hdrift.trans (F.drift nn i hu.lt))⟩

private theorem pull_agrees {K : Type} [Group K] (s : Signed) (P : Finset Cover)
    (U V : Links ℤ K) (h : ∀ e ∈ linksIn (P.image s.act), U e = V e) :
    Agrees (P : Set Cover) (pull s 0 U) (pull s 0 V) := by
  classical
  rintro ⟨x, i⟩ hx hy
  let d := (posDir i).rotate s
  have hxy : s.act (x + step i) = s.act x + d.vec := by
    rw [Signed.act_add, Step.vec_rotate, Step.vec_pos]
  change d.read U (affine s 0 x) = d.read V (affine s 0 x)
  simp only [affine, add_zero]
  have hx' : s.act x ∈ P.image s.act := Finset.mem_image_of_mem _ hx
  have hy' : s.act x + d.vec ∈ P.image s.act :=
    hxy ▸ Finset.mem_image_of_mem _ hy
  cases hd : d.neg with
  | false =>
    have he : (s.act x, d.dir) ∈ linksIn (P.image s.act) := by
      simp only [Step.vec, hd, Bool.false_eq_true, if_false] at hy'
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx', Finset.mem_univ _⟩, hy'⟩
    simp [Step.read, Step.used, hd, h _ he]
  | true =>
    have he : (s.act x - step d.dir, d.dir) ∈ linksIn (P.image s.act) := by
      simp only [Step.vec, hd, if_true, ← sub_eq_add_neg] at hy'
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy', Finset.mem_univ _⟩,
        by simpa only [sub_add_cancel] using hx'⟩
    simp [Step.read, Step.used, hd, h _ he]

private theorem agrees_mono {K : Type} {P Q : Finset Cover} {U V : Links ℤ K}
    (h : Agrees (Q : Set Cover) U V) (hle : P ⊆ Q) : Agrees (P : Set Cover) U V :=
  fun e hx hy => h e (hle hx) (hle hy)

private theorem atom_agrees {Gg : YM.Gauge} {k : ℕ} (a : Atom Gg k)
    {U V : CoverConfig Gg} (h : Agrees (a.stencil : Set Cover) U V) :
    a.poly (fun j => (a.leg j).eval U) = a.poly (fun j => (a.leg j).eval V) := by
  classical
  congr 1
  funext j
  apply (a.leg j).covered U V
  exact agrees_mono h fun x hx => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)

private theorem term_dep {n : ℕ} (R : PathData (G n)) (clip : Clip) (α : ℝ)
    (t : Signed × WKind) :
    YMFlow.DependsOn (fun V => wTerm R clip α t (read V)) (wSupport R t : Set (YMFlow.Link ℤ)) := by
  classical
  rcases t with ⟨s, t⟩
  intro U V h
  have ha := pull_agrees s (wStencil R t) (read U) (read V)
    (fun e he => congrArg toEl (h e he))
  cases t with
  | plaq q =>
    have ht := travel_local (K := (G n).El) 0 (square q.val.1 q.val.2)
      (pull s 0 (read U)) (pull s 0 (read V)) (fun e hx hy =>
        ha e (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy))
    simp only [wTerm, faceValue, ht]
  | row q i i' =>
    have h₁ := (R.row q i).2.covered _ _ (agrees_mono ha Finset.subset_union_left)
    have h₂ := (R.row q i').2.covered _ _ (agrees_mono ha Finset.subset_union_right)
    simp only [wTerm, h₁, h₂]
  | cubic k => simp only [wTerm, atom_agrees _ ha]
  | quartic k => simp only [wTerm, atom_agrees _ ha]
  | loop k => simp only [wTerm, atom_agrees _ ha]

private theorem pull_gauge_zero {K : Type} [Group K] (s : Signed) (g : Cover → K)
    (U : Links ℤ K) :
    pull s 0 (YM.Lattice.gauge g U) = YM.Lattice.gauge (g ∘ s.act) (pull s 0 U) := by
  funext e
  have he : s.act (e.1 + step e.2) = s.act e.1 + ((posDir e.2).rotate s).vec := by
    rw [Signed.act_add, Step.vec_rotate, Step.vec_pos]
  simp only [pull, Step.gauge_read, affine, add_zero, YM.Lattice.gauge, Function.comp_apply, he]

private theorem face_gauge {K : Type} [Group K] (g : Cover → K) (U : Links ℤ K)
    (p : Face ℤ) :
    faceValue (YM.Lattice.gauge g U) p = g p.1 * faceValue U p * (g p.1)⁻¹ := by
  simp only [faceValue, travel_gauge, square_stop]

private theorem slot_gauge {Gg : YM.Gauge} (g : Cover → Gg.El) (U : CoverConfig Gg)
    (a : Slot) : a.eval (YM.Lattice.gauge g U) = Gg.adjoint (g 0) (a.eval U) := by
  simp only [Slot.eval, travel_gauge, face_gauge, Gg.curvature_conjugate, ← Gg.adjoint_mul]
  congr 1
  simp [Slot.offset, mul_assoc]

private theorem term_gauge {n : ℕ} (R : PathData (G n)) (clip : Clip) (α : ℝ)
    {σ C Λ : ℝ} (hb : R.Bounds clip σ C Λ) (t : Signed × WKind) :
    YMFlow.GaugeInv (fun V => wTerm R clip α t (read V)) := by
  rcases t with ⟨s, t⟩
  intro g U
  have hread : read (YMFlow.gaugeAct g U) =
      YM.Lattice.gauge (readGauge g) (read U) := by
    funext e
    rfl
  have hin := ((LinearMap.norm_map_iff_inner_map_map
    ((G n).adjoint ((readGauge g ∘ s.act) 0))).mp ((G n).norm_adjoint _))
  cases t with
  | plaq q =>
    simp only [wTerm, hread, pull_gauge_zero, face_gauge, YM.Gauge.chord_conj]
  | row q i i' =>
    simp only [wTerm, hread, pull_gauge_zero, slot_gauge, hin]
  | cubic k =>
    simp only [wTerm, hread, pull_gauge_zero, slot_gauge]
    rw [(hb.invariant k).2.1 _ _]
  | quartic k =>
    simp only [wTerm, hread, pull_gauge_zero, slot_gauge]
    rw [(hb.invariant k).2.2 _ _]
  | loop k =>
    simp only [wTerm, hread, pull_gauge_zero, slot_gauge]
    rw [(hb.invariant k).1 _ _]

open scoped ContDiff

/-- The noncommutative product bound follows by the binomial formula for each derivative order. -/
private theorem prod_jet {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
    (x : E) (j : ℕ) (B : ℝ) (hB : 0 ≤ B) (fs : List (E → A))
    (hs : ∀ f ∈ fs, ContDiff ℝ ω f)
    (hb : ∀ f ∈ fs, ∀ k ≤ j, ‖iteratedFDeriv ℝ k f x‖ ≤ B ^ k) :
    ContDiff ℝ ω (fun y => (fs.map (· y)).prod) ∧
      ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun y => (fs.map (· y)).prod) x‖ ≤
        (fs.length * B) ^ k := by
  induction fs with
  | nil =>
    refine ⟨contDiff_const, fun k _ => ?_⟩
    cases k <;> simp [iteratedFDeriv_succ_const]
  | cons f fs ih =>
    have hf := hs f List.mem_cons_self
    have hfb := hb f List.mem_cons_self
    obtain ⟨hs', hb'⟩ := ih (fun g hg => hs g (List.mem_cons_of_mem _ hg))
      (fun g hg => hb g (List.mem_cons_of_mem _ hg))
    simp only [List.map_cons, List.prod_cons]
    refine ⟨hf.mul hs', fun k hk => ?_⟩
    refine (norm_iteratedFDeriv_mul_le hf hs' x (show (k : WithTop ℕ∞) ≤ ω from le_top)).trans ?_
    have he : ((fs.length + 1 : ℕ) * B) = B + fs.length * B := by push_cast; ring
    rw [List.length_cons, he, add_pow]
    refine Finset.sum_le_sum fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    calc
      _ ≤ (k.choose i : ℝ) * B ^ i * (fs.length * B) ^ (k - i) := by
        gcongr
        · exact hfb i (hik.trans hk)
        · exact hb' (k - i) ((Nat.sub_le ..).trans hk)
      _ = _ := by ring

section MatrixJets

-- Unitary letters have norm one in the operator norm, independently of the walk length.

open scoped Matrix.Norms.L2Operator

private abbrev Mat (n : ℕ) := Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ

private def toMat (n : ℕ) (u : (G n).El) : Mat n := (G n).mat u

private noncomputable def lieMat (n : ℕ) : YMFlow.Lie (n + 2) →L[ℝ] Mat n :=
  ({ toFun := YMFlow.Lie.mat
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : YMFlow.Lie (n + 2) →ₗ[ℝ] Mat n).toContinuousLinearMap

private noncomputable def linkMat {n : ℕ} (X : Finset (YMFlow.Link ℤ)) (e : YMFlow.Link ℤ) :
    (X → YMFlow.Lie (n + 2)) →L[ℝ] Mat n := by
  classical
  exact if he : e ∈ X then (lieMat n).comp (ContinuousLinearMap.proj ⟨e, he⟩) else 0

private theorem linkMat_apply {n : ℕ} (X : Finset (YMFlow.Link ℤ)) (e : YMFlow.Link ℤ)
    (a : X → YMFlow.Lie (n + 2)) :
    linkMat X e a = (YMFlow.extendZero X a e).mat := by
  classical
  by_cases he : e ∈ X
  · simp [linkMat, YMFlow.extendZero, he, lieMat]
  · simp [linkMat, YMFlow.extendZero, he]
    rfl

private theorem linkMat_norm {n : ℕ} (X : Finset (YMFlow.Link ℤ)) (e : YMFlow.Link ℤ) :
    ‖linkMat (n := n) X e‖ ≤ ‖lieMat n‖ := by
  classical
  by_cases he : e ∈ X
  · rw [linkMat, dif_pos he]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
        rw [one_mul]
        exact norm_le_pi_norm a ⟨e, he⟩))
  · rw [linkMat, dif_neg he]
    rw [ContinuousLinearMap.opNorm_zero]
    exact norm_nonneg (lieMat n)

private theorem matrix_exp_jet {n j : ℕ} :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Finset (YMFlow.Link ℤ)) (e : YMFlow.Link ℤ),
      ContDiff ℝ ω (NormedSpace.exp ∘ linkMat (n := n) X e) ∧
      ∀ k ≤ j, ‖iteratedFDeriv ℝ k (NormedSpace.exp ∘ linkMat (n := n) X e) 0‖ ≤ B ^ k := by
  let f : Mat n → Mat n := NormedSpace.exp
  have hf : ContDiff ℝ ω f :=
    (show AnalyticOnNhd ℝ f Set.univ from fun x _ => NormedSpace.exp_analytic x).contDiff
  let D := (Finset.range (j + 1)).sup fun k => ‖iteratedFDeriv ℝ k f 0‖₊
  let M := max 1 ‖lieMat n‖
  let B := max 1 (D : ℝ) * M
  have hD : 1 ≤ max 1 (D : ℝ) := le_max_left ..
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨B, one_le_mul_of_one_le_of_one_le hD hM, fun X e => ⟨hf.comp (linkMat X e).contDiff, ?_⟩⟩
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    simp [Function.comp_def, norm_iteratedFDeriv_zero]
  have hnorm : ‖iteratedFDeriv ℝ k f 0‖ ≤ (D : ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k => ‖iteratedFDeriv ℝ k f 0‖₊)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [(linkMat X e).iteratedFDeriv_comp_right hf 0 (show (k : WithTop ℕ∞) ≤ ω from le_top), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show B ^ k = (max 1 (D : ℝ)) ^ k * M ^ k from mul_pow ..]
  gcongr
  · exact hnorm.trans ((le_max_right ..).trans (le_self_pow₀ hD hk0))
  · exact (linkMat_norm X e).trans (le_max_right ..)

private noncomputable def starIso (n : ℕ) : Mat n ≃ₗᵢ[ℝ] Mat n where
  toLinearEquiv := (starL ℝ : Mat n ≃L[ℝ] Mat n).toLinearEquiv
  norm_map' := norm_star

private noncomputable def rightUnitary (n : ℕ) (u : (G n).El) : Mat n →ₗᵢ[ℝ] Mat n where
  toLinearMap := ((ContinuousLinearMap.mul ℝ (Mat n)).flip ((G n).mat u)).toLinearMap
  norm_map' := fun a => CStarRing.norm_mul_mem_unitary a u.val.property

private theorem read_chart_jet {n j : ℕ} :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Finset (YMFlow.Link ℤ)) (U : YMFlow.Field ℤ (YMFlow.SU (n + 2))) e,
      ContDiff ℝ ω (fun a => (toMat n (read (YMFlow.expMul (YMFlow.extendZero X a) U) e) : Mat n)) ∧
      ∀ k ≤ j, ‖iteratedFDeriv ℝ k
        (fun a => (toMat n (read (YMFlow.expMul (YMFlow.extendZero X a) U) e) : Mat n)) 0‖ ≤ B ^ k := by
  obtain ⟨B, hB, h⟩ := matrix_exp_jet (n := n) (j := j)
  refine ⟨B, hB, fun X U e => ?_⟩
  let L := rightUnitary n (toEl (U e))
  have he (a : X → YMFlow.Lie (n + 2)) :
      (toMat n (read (YMFlow.expMul (YMFlow.extendZero X a) U) e) : Mat n) =
        L ((NormedSpace.exp ∘ linkMat X e) a) := by
    change toMat n (toEl (YMFlow.expSU (YMFlow.extendZero X a e) * U e)) = _
    rw [toMat, toEl_mul, (G n).mat_mul, mat_toEl, Function.comp_apply, linkMat_apply]
    rfl
  simp_rw [he]
  refine ⟨L.toContinuousLinearMap.contDiff.comp (h X e).1, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (L ∘ (NormedSpace.exp ∘ linkMat X e)) 0‖ ≤ _
  exact (L.norm_iteratedFDeriv_comp_left (h X e).1.contDiffAt (i := k) le_top).trans_le ((h X e).2 k hk)

private theorem step_jet {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (V : E → CoverConfig (G n)) {B : ℝ}
    (hV : ∀ e, ContDiff ℝ ω (fun y => toMat n (V y e)) ∧
      ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun y => toMat n (V y e)) x‖ ≤ B ^ k)
    (d : Step) (z : Cover) :
    ContDiff ℝ ω (fun y => toMat n (d.read (V y) z)) ∧
    ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun y => toMat n (d.read (V y) z)) x‖ ≤ B ^ k := by
  cases hd : d.neg with
  | false => simpa only [Step.read, hd, Bool.false_eq_true, if_false] using hV (d.used z)
  | true =>
    let L := starIso n
    have he (y : E) : toMat n (d.read (V y) z) = L (toMat n (V y (d.used z))) := by
      simp only [Step.read, hd, if_true, toMat]
      exact (G n).mat_inv _
    simp_rw [he]
    refine ⟨L.toLinearIsometry.toContinuousLinearMap.contDiff.comp (hV _).1, fun k hk => ?_⟩
    change ‖iteratedFDeriv ℝ k (L ∘ fun y => toMat n (V y (d.used z))) x‖ ≤ _
    rw [L.norm_iteratedFDeriv_comp_left]
    exact (hV _).2 k hk

private theorem travel_jet {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (V : E → CoverConfig (G n)) {B : ℝ} (hB : 0 ≤ B)
    (hV : ∀ e, ContDiff ℝ ω (fun y => (toMat n (V y e) : Mat n)) ∧
      ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun y => (toMat n (V y e) : Mat n)) x‖ ≤ B ^ k)
    (a : Cover) (w : Walk) :
    ContDiff ℝ ω (fun y => (toMat n (travel (V y) a w) : Mat n)) ∧
      ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun y => (toMat n (travel (V y) a w) : Mat n)) x‖ ≤
        (w.length * B) ^ k := by
  let letters (u : Cover) (l : Walk) : List (E → Mat n) :=
    (l.zip (visits u l)).map fun (d, z) y => toMat n (d.read (V y) z)
  have he (u : Cover) (l : Walk) (y : E) :
      ((letters u l).map (· y)).prod = toMat n (travel (V y) u l) := by
    induction l generalizing u with
    | nil => exact (G n).mat_one.symm
    | cons d l ih =>
      change (toMat n (d.read (V y) u) : Mat n) * ((letters (u + d.vec) l).map (· y)).prod = _
      rw [ih, travel]
      exact ((G n).mat_mul _ _).symm
  have hlen (u : Cover) (l : Walk) : (letters u l).length = l.length := by
    induction l generalizing u with
    | nil => rfl
    | cons d l ih =>
      change (letters (u + d.vec) l).length + 1 = l.length + 1
      rw [ih]
  have hall (f : E → Mat n) (hf : f ∈ letters a w) :
      ContDiff ℝ ω f ∧ ∀ k ≤ j, ‖iteratedFDeriv ℝ k f x‖ ≤ B ^ k := by
    obtain ⟨⟨d, z⟩, _, rfl⟩ := List.mem_map.mp hf
    exact step_jet x V hV d z
  simpa only [he, hlen] using prod_jet x j B hB (letters a w)
    (fun f hf => (hall f hf).1) (fun f hf => (hall f hf).2)

private theorem pull_chart_jet {n j : ℕ} :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Finset (YMFlow.Link ℤ)) (U : YMFlow.Field ℤ (YMFlow.SU (n + 2))) s
      (a : Cover) (w : Walk),
      YM.Push.Uniform.Allows j
        (fun y => (toMat n (travel (pull s 0 (read (YMFlow.expMul (YMFlow.extendZero X y) U))) a w) : Mat n))
        0 ((1 + w.length * B) ^ j) := by
  obtain ⟨B, hB, h⟩ := read_chart_jet (n := n) (j := j)
  refine ⟨B, hB, fun X U s a w => ?_⟩
  let V (y : X → YMFlow.Lie (n + 2)) := pull s 0 (read (YMFlow.expMul (YMFlow.extendZero X y) U))
  have hV (e : Edge Cover) :
      ContDiff ℝ ω (fun y => (toMat n (V y e) : Mat n)) ∧
      ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun y => (toMat n (V y e) : Mat n)) 0‖ ≤ B ^ k := by
    exact step_jet 0 (fun y => read (YMFlow.expMul (YMFlow.extendZero X y) U))
      (h X U) ((posDir e.2).rotate s) (affine s 0 e.1)
  obtain ⟨hs, hj⟩ := travel_jet 0 V (zero_le_one.trans hB) hV a w
  refine ⟨hs.contDiffAt, fun k hk => (hj k hk).trans ?_⟩
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk)

end MatrixJets

private def termLength {Gg : YM.Gauge} (R : PathData Gg) : WKind → ℕ
  | .plaq _ => 4
  | .row q i i' => (R.row q i).2.length + (R.row q i').2.length
  | .cubic k => (R.cubic k).length
  | .quartic k => (R.quartic k).length
  | .loop k => (R.loop k).length

private theorem visits_bound {x y : Cover} (w : Walk) (hy : y ∈ visits x w) (i : Axis) :
    (y i).natAbs ≤ (x i).natAbs + w.length := by
  induction w generalizing x with
  | nil =>
    simp only [visits, List.mem_singleton] at hy
    simp [hy]
  | cons d w ih =>
    rw [visits, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp
    · have hstep : ((d.vec : Cover) i).natAbs ≤ 1 := by
        unfold Step.vec
        split <;> by_cases he : i = d.dir <;> simp [step, he]
      have h := ih hy
      have hh := Int.natAbs_add_le (x i) ((d.vec : Cover) i)
      change (y i).natAbs ≤ (x i).natAbs + (w.length + 1)
      change (y i).natAbs ≤ (x i + (d.vec : Cover) i).natAbs + w.length at h
      omega

private theorem end_mem_visits (w : Walk) (x : Cover) :
    YM.Lattice.stop x w ∈ visits x w := by
  induction w generalizing x with
  | nil => simp [YM.Lattice.stop, visits]
  | cons d w ih => exact List.mem_cons_of_mem _ (ih _)

private theorem slot_stencil_bound (a : Slot) (y : Cover) (hy : y ∈ a.stencil) (i : Axis) :
    (y i).natAbs ≤ a.length := by
  classical
  rw [Slot.stencil, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hy
  rcases hy with h | h
  · have hh := visits_bound a.walk h i
    simpa [Slot.length] using hh.trans (Nat.le_add_right _ 4)
  · have hh := visits_bound _ h i
    have hoff := visits_bound a.walk (end_mem_visits a.walk 0) i
    simp only [Pi.zero_apply, Int.natAbs_zero, zero_add] at hoff
    exact hh.trans (Nat.add_le_add_right hoff 4)

private theorem atom_stencil_bound {Gg : YM.Gauge} {k : ℕ} (a : Atom Gg k)
    (y : Cover) (hy : y ∈ a.stencil) (i : Axis) : (y i).natAbs ≤ a.length := by
  classical
  rw [Atom.stencil, Finset.mem_insert, Finset.mem_biUnion] at hy
  rcases hy with rfl | ⟨j, hj, hj'⟩
  · simp
  · exact (slot_stencil_bound _ _ hj' i).trans (Finset.single_le_sum (f := fun i => (a.leg i).length) (fun _ _ => Nat.zero_le _) hj)

private theorem stencil_bound {Gg : YM.Gauge} (R : PathData Gg) (t : WKind)
    (y : Cover) (hy : y ∈ wStencil R t) (i : Axis) : (y i).natAbs ≤ termLength R t := by
  cases t with
  | plaq q =>
    simpa [termLength, square] using visits_bound _ (List.mem_toFinset.mp hy) i
  | row q a b =>
    rcases Finset.mem_union.mp hy with ha | hb
    · exact (slot_stencil_bound _ _ ha i).trans (Nat.le_add_right _ _)
    · exact (slot_stencil_bound _ _ hb i).trans (Nat.le_add_left _ _)
  | cubic k => exact atom_stencil_bound _ _ hy i
  | quartic k => exact atom_stencil_bound _ _ hy i
  | loop k => exact atom_stencil_bound _ _ hy i

private theorem support_radius {Gg : YM.Gauge} (R : PathData Gg) (t : Signed × WKind)
    (e : YMFlow.Link ℤ) (he : e ∈ wSupport R t) (i : Axis) :
    (e.1 i).natAbs ≤ termLength R t.2 := by
  classical
  obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  obtain ⟨j, rfl⟩ := t.1.perm.surjective i
  rw [← heq, Signed.act_at]
  split <;> simpa using stencil_bound R t.2 z hz j

private theorem support_diameter {Gg : YM.Gauge} (R : PathData Gg) (t : Signed × WKind) :
    YMFlow.dOrigin (wSupport R t) ≤ 2 * termLength R t.2 := by
  classical
  apply max_le
  · unfold YMFlow.sdiam YMFlow.ldist YMFlow.pdist
    refine Finset.sup_le fun p hp => Finset.sup_le fun i _ => ?_
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    change (p.1.1 i - p.2.1 i).natAbs ≤ _
    exact (Int.natAbs_sub_le ..).trans (by
      rw [two_mul]
      exact Nat.add_le_add (support_radius R t _ ha i) (support_radius R t _ hb i))
  · unfold YMFlow.pdist
    refine Finset.sup_le fun e he => Finset.sup_le fun i _ => ?_
    change (e.1 i - 0).natAbs ≤ _
    rw [sub_zero, two_mul]
    exact (support_radius R t e he i).trans (Nat.le_add_right _ _)

section TermJets

open scoped Matrix.Norms.L2Operator BigOperators
open YM.Push.Uniform

private noncomputable def curvatureMap (n : ℕ) : Mat n →L[ℝ] (G n).Color :=
  ((G n).projectColor : Mat n →ₗ[ℝ] (G n).Color).toContinuousLinearMap.comp
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Mat n) - (starIso n).toLinearIsometry.toContinuousLinearMap))

private theorem curvatureMap_apply (n : ℕ) (u : (G n).El) :
    curvatureMap n (toMat n u) = (G n).curvature u := by
  change (G n).projectColor ((1 / 2 : ℝ) • ((G n).mat u - star ((G n).mat u))) = _
  rw [YM.Gauge.curvature, (G n).mat_inv]

private def closedWalk (a : Slot) : Walk :=
  a.walk ++ square a.plaq.val.1 a.plaq.val.2 ++ YM.Lattice.reverse a.walk

private theorem slot_closed {n : ℕ} (a : Slot) (V : CoverConfig (G n)) :
    a.eval V = (G n).curvature (travel V 0 (closedWalk a)) := by
  rw [closedWalk, travel_append, travel_append, YM.Lattice.stop_append, square_stop, travel_reverse]
  exact ((G n).curvature_conjugate _ _).symm

private theorem slot_jet {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (V : E → CoverConfig (G n)) (a : Slot) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : Walk, Allows j (fun y => toMat n (travel (V y) 0 w)) x ((1 + w.length * B) ^ j))
    {l : ℕ} (hl : a.length ≤ l) :
    Allows j (fun y => a.eval (V y)) x (‖curvatureMap n‖ * (1 + l * (2 * B)) ^ j) := by
  have hw : (closedWalk a).length ≤ 2 * l := by
    simp only [closedWalk, List.length_append, YM.Lattice.reverse, List.length_map, List.length_reverse]
    change a.walk.length + 4 + a.walk.length ≤ 2 * l
    change a.walk.length + 4 ≤ l at hl
    omega
  simp_rw [slot_closed a, ← curvatureMap_apply]
  refine ((h (closedWalk a)).linear (curvatureMap n) le_rfl).mono ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity) _
  apply add_le_add_right
  calc
    ((closedWalk a).length : ℝ) * B ≤ (2 * l) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hB
    _ = l * (2 * B) := by ring

private noncomputable def priceMap (n : ℕ) : Mat n →L[ℝ] ℝ :=
  (-( (G n).repDim : ℝ)⁻¹) • Complex.reCLM.comp
    (Matrix.traceLinearMap (Fin (n + 2)) ℝ ℂ).toContinuousLinearMap

private theorem priceMap_apply (n : ℕ) (u : (G n).El) :
    1 + priceMap n (toMat n u) = (G n).price u := by
  change 1 + (-((G n).repDim : ℝ)⁻¹) * ((G n).mat u).trace.re = _
  rw [YM.Gauge.price, div_eq_mul_inv]
  ring

private theorem prod_allows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {j : ℕ} {ι : Type*} (S : Finset ι) (f : ι → E → ℝ)
    {C : ℝ} (h : ∀ i ∈ S, Allows j (f i) x C) :
    Allows j (fun y => ∏ i ∈ S, f i y) x ((2 ^ j * C) ^ S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, pow_zero] using
      (allows_const (n := j) x (v := (1 : ℝ)) (by simp : ‖(1 : ℝ)‖ ≤ 1))
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    simpa only [mul_one, ContinuousLinearMap.mul_apply'] using
      (h i (Finset.mem_insert_self _ _)).bilinear (ContinuousLinearMap.mul ℝ ℝ)
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

private theorem atom_jet {n j k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (V : E → CoverConfig (G n)) (a : Atom (G n) k) {C : ℝ}
    (h : ∀ i, Allows j (fun y => (a.leg i).eval (V y)) x C) :
    Allows j (fun y => a.poly fun i => (a.leg i).eval (V y)) x
      (a.magnitude * (2 ^ j * C) ^ k) := by
  unfold Atom.poly Atom.magnitude
  rw [Finset.sum_mul]
  refine allows_sum fun b _ => ?_
  have hcoord (i : Fin k) :
      Allows j (fun y => (a.leg i).eval (V y) (b i)) x C := by
    let L : (G n).Color →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ => ℝ) (b i)
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact PiLp.norm_apply_le x (b i)
    change Allows j (fun y => L ((a.leg i).eval (V y))) x C
    simpa only [one_mul] using (h i).linear L hL
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    (prod_allows Finset.univ _ fun i _ => hcoord i).smul (a.coeff b)

private noncomputable def termMagnitude {Gg : YM.Gauge} (R : PathData Gg) (clip : Clip) (α : ℝ) :
    WKind → ℝ
  | .plaq _ => |clip.direct|
  | .row q i i' => |(R.row q i).1| * |(R.row q i').1| / 2
  | .cubic k => (R.cubic k).magnitude
  | .quartic k => (R.quartic k).magnitude
  | .loop k => |α⁻¹| * (R.loop k).magnitude

private theorem termMagnitude_nonneg {Gg : YM.Gauge} (R : PathData Gg) (clip : Clip) (α : ℝ)
    (t : WKind) : 0 ≤ termMagnitude R clip α t := by
  cases t <;> simp only [termMagnitude, Atom.magnitude] <;> positivity

private theorem average_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {x : E} {f : E → ℝ} {C : ℝ} (h : Allows j f x C) :
    Allows j (fun y => (Fintype.card Signed : ℝ)⁻¹ * f y) x C := by
  have hc : (1 : ℝ) ≤ Fintype.card Signed := by
    exact_mod_cast Fintype.card_pos (α := Signed)
  refine ((h.smul (Fintype.card Signed : ℝ)⁻¹).mono ?_)
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left h.nonneg (inv_le_one_of_one_le₀ hc)

private theorem atom_jet_le {n j k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (V : E → CoverConfig (G n)) (a : Atom (G n) k) {C A : ℝ}
    (h : ∀ i, Allows j (fun y => (a.leg i).eval (V y)) x C)
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hle : 2 ^ j * C ≤ A) (hk : k ≤ 5) :
    Allows j (fun y => a.poly fun i => (a.leg i).eval (V y)) x (a.magnitude * A ^ 5) := by
  refine (atom_jet V a h).mono (mul_le_mul_of_nonneg_left ?_ (by unfold Atom.magnitude; positivity))
  exact (pow_le_pow_left₀ (by positivity) hle k).trans (pow_le_pow_right₀ hA hk)

private noncomputable def jetConst (n j : ℕ) : ℝ :=
  2 ^ j * (1 + ‖curvatureMap n‖ + ‖priceMap n‖ + ‖(innerSL ℝ : (G n).Color →L[ℝ] (G n).Color →L[ℝ] ℝ)‖)

private theorem plaquette_jet {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (V : E → CoverConfig (G n)) (q : PlaqAxes) {P : ℝ} (hP : 1 ≤ P)
    (hwalk' : Allows j (fun y => toMat n (faceValue (V y) (0, q))) x P)
    (hA : 1 ≤ jetConst n j * P) :
    Allows j (fun y => (G n).price (faceValue (V y) (0, q))) x ((jetConst n j * P) ^ 5) := by
  let A := jetConst n j * P
  have hTwo : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hp := (allows_const (n := j) x (v := (1 : ℝ)) (by simp : ‖(1 : ℝ)‖ ≤ 1)).add
    (hwalk'.linear (priceMap n) le_rfl)
  simp_rw [priceMap_apply] at hp
  refine hp.mono ((?_ : 1 + ‖priceMap n‖ * P ≤ A).trans (le_self_pow₀ hA (by decide)))
  calc
    _ ≤ (1 + ‖priceMap n‖) * P := by nlinarith
    _ ≤ A := by
      unfold A jetConst
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hP)
      have hcurv := norm_nonneg (curvatureMap n)
      have hinner := norm_nonneg (innerSL ℝ : (G n).Color →L[ℝ] (G n).Color →L[ℝ] ℝ)
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hTwo)
      linarith only [hcurv, hinner]

private theorem row_jet {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f g : E → (G n).Color} {P C : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C)
    (hCA : 2 ^ j * C ≤ jetConst n j * P) (hA : 1 ≤ jetConst n j * P)
    (hf : Allows j f x C) (hg : Allows j g x C) :
    Allows j (fun y => inner ℝ (f y) (g y)) x ((jetConst n j * P) ^ 5) := by
  let A := jetConst n j * P
  have hTwo : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  let L : (G n).Color →L[ℝ] (G n).Color →L[ℝ] ℝ := innerSL ℝ
  have hr := hf.bilinear L hg (M := ‖L‖) le_rfl
  have hRow : 2 ^ j * ‖L‖ * C * C ≤ A ^ 5 := by
    have hL : 2 ^ j * ‖L‖ ≤ A := by
      unfold A jetConst
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hP)
      gcongr
      dsimp only [L]
      linarith only [norm_nonneg (curvatureMap n), norm_nonneg (priceMap n)]
    have hC' : C ≤ A := (le_mul_of_one_le_left hC hTwo).trans hCA
    calc
      _ ≤ A * A * A := by gcongr
      _ = A ^ 3 := by ring
      _ ≤ A ^ 5 := pow_le_pow_right₀ hA (by decide)
  exact hr.mono hRow

private theorem jetConst_bounds (n j : ℕ) {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ jetConst n j * P ∧ 2 ^ j * (‖curvatureMap n‖ * P) ≤ jetConst n j * P := by
  let A := jetConst n j * P
  have hTwo : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  constructor
  ·
    apply one_le_mul_of_one_le_of_one_le _ hP
    unfold jetConst
    exact one_le_mul_of_one_le_of_one_le hTwo (by
      linarith only [norm_nonneg (curvatureMap n), norm_nonneg (priceMap n),
        norm_nonneg (innerSL ℝ : (G n).Color →L[ℝ] (G n).Color →L[ℝ] ℝ)])
  ·
    dsimp only [A, jetConst]
    rw [mul_assoc]
    gcongr
    linarith only [norm_nonneg (priceMap n),
      norm_nonneg (innerSL ℝ : (G n).Color →L[ℝ] (G n).Color →L[ℝ] ℝ)]

private theorem term_jet {n j : ℕ} :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (R : PathData (G n)) clip α t X (U : YMFlow.Field ℤ (YMFlow.SU (n + 2))),
      Allows j (YMFlow.chart (fun V => wTerm R clip α t (read V)) X U) 0
        (termMagnitude R clip α t.2 * (jetConst n j * (1 + termLength R t.2 * (2 * B)) ^ j) ^ 5) := by
  obtain ⟨B, hB, hwalk⟩ := pull_chart_jet (n := n) (j := j)
  refine ⟨B, hB, fun R clip α ⟨s, t⟩ X U => ?_⟩
  let V (y : X → YMFlow.Lie (n + 2)) := pull s 0 (read (YMFlow.expMul (YMFlow.extendZero X y) U))
  let l := termLength R t
  let P := (1 + l * (2 * B)) ^ j
  let C := ‖curvatureMap n‖ * P
  let A := jetConst n j * P
  have hC : 0 ≤ C := by dsimp [C, P]; positivity
  have hP : 1 ≤ P := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  obtain ⟨hA, hCA⟩ := jetConst_bounds n j hP
  have hs (a : Slot) (ha : a.length ≤ l) :
      Allows j (fun y => a.eval (V y)) 0 C :=
    slot_jet V a (zero_le_one.trans hB) (hwalk X U s 0) ha
  have hatom {k : ℕ} (a : Atom (G n) k) (ha : a.length ≤ l) (hk : k ≤ 5) :
      Allows j (fun y => a.poly fun i => (a.leg i).eval (V y)) 0 (a.magnitude * A ^ 5) :=
    atom_jet_le V a (fun i => hs _ ((Finset.single_le_sum (f := fun i => (a.leg i).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha)) hC hA hCA hk
  change Allows j _ 0 (termMagnitude R clip α t * A ^ 5)
  cases t with
  | plaq q =>
    have hwalk' : Allows j (fun y => toMat n (faceValue (V y) (0, q))) 0 P := by
      refine (hwalk X U s 0 (square q.val.1 q.val.2)).mono ?_
      change (1 + (4 : ℝ) * B) ^ j ≤ (1 + (4 : ℝ) * (2 * B)) ^ j
      gcongr; linarith
    have hp' := plaquette_jet V q hP hwalk' hA
    apply average_jet
    convert hp'.smul clip.direct using 1
    · funext y
      simp only [YM.Gauge.chord_price, smul_eq_mul, V]
      ring
    · rfl
  | row q i i' =>
    have hr := row_jet hP hC hCA hA (hs (R.row q i).2 (Nat.le_add_right ..))
      (hs (R.row q i').2 (Nat.le_add_left ..))
    apply average_jet
    have hh := hr.smul ((R.row q i).1 * (R.row q i').1 / 2)
    simp only [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    convert hh using 1
    · funext y
      simp only [smul_eq_mul, V]
      ring
    · rfl
  | cubic k => exact average_jet (hatom (R.cubic k) le_rfl (by decide))
  | quartic k => exact average_jet (hatom (R.quartic k) le_rfl (by decide))
  | loop k =>
    have hh := (average_jet (hatom (R.loop k) le_rfl (by decide))).smul α⁻¹
    convert hh using 1
    · funext y
      simp only [YMFlow.chart, wTerm, smul_eq_mul, V]
      ring
    · simp [termMagnitude, mul_assoc]

end TermJets

open scoped ENNReal BigOperators Matrix.Norms.L2Operator

private theorem poly_absorb (σ B : ℝ) (hσ : 0 < σ) (hB : 1 ≤ B) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℕ, (1 + l * (2 * B)) ^ r ≤ K * Real.exp (σ / 2 * l) := by
  let C := 4 * B / σ
  refine ⟨C ^ r * r.factorial * Real.exp (σ / 2), by positivity, fun l => ?_⟩
  let x := σ / 2 * (1 + l)
  have he : C * x = 2 * B * (1 + l) := by
    dsimp [C, x]
    field_simp
    ring
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have habs := (div_le_iff₀ (show (0 : ℝ) < r.factorial by positivity)).mp
    (Real.pow_div_factorial_le_exp x hx r)
  calc
    _ ≤ (C * x) ^ r := by
      rw [he]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ = C ^ r * x ^ r := mul_pow ..
    _ ≤ C ^ r * (Real.exp x * r.factorial) := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := by
      rw [show x = σ / 2 + σ / 2 * l by dsimp [x]; ring, Real.exp_add]
      ring

/-- Reserve half the path width for the derivative polynomial and half for the support weight. -/
private theorem term_majorant (n j : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : PathData (G n)) clip α t c, 0 < c → c ≤ σ / 4 →
      ENNReal.ofReal (Real.exp (c * YMFlow.dOrigin (wSupport R t))) *
        YMFlow.cNorm (fun V => wTerm R clip α t (read V)) (wSupport R t) j ≤
      ENNReal.ofReal (K * (termMagnitude R clip α t.2 * Real.exp (σ * termLength R t.2))) := by
  obtain ⟨B, hB, hjet⟩ := term_jet (n := n) (j := j)
  obtain ⟨K, hK, hpoly⟩ := poly_absorb σ B hσ hB (j * 5)
  have hJ : 0 ≤ jetConst n j := by unfold jetConst; positivity
  refine ⟨jetConst n j ^ 5 * K, mul_nonneg (pow_nonneg hJ _) hK, fun R clip α t c hc hcs => ?_⟩
  let l := termLength R t.2
  let m := termMagnitude R clip α t.2
  have hm : 0 ≤ m := termMagnitude_nonneg R clip α t.2
  have hnorm : YMFlow.cNorm (fun V => wTerm R clip α t (read V)) (wSupport R t) j ≤
      ENNReal.ofReal (m * (jetConst n j * (1 + l * (2 * B)) ^ j) ^ 5) := by
    refine iSup_le fun k => iSup_le fun hk => iSup_le fun U => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hjet R clip α t (wSupport R t) U).norm_le k
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  refine (mul_le_mul_right hnorm _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have he : c * (YMFlow.dOrigin (wSupport R t) : ℝ) ≤ σ / 2 * l := by
    calc
      _ ≤ (σ / 4) * (2 * l) := mul_le_mul hcs (by exact_mod_cast support_diameter R t)
        (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  rw [mul_pow, ← pow_mul]
  calc
    _ ≤ Real.exp (σ / 2 * l) * (m * (jetConst n j ^ 5 * (K * Real.exp (σ / 2 * l)))) := by
      exact mul_le_mul (Real.exp_le_exp.mpr he)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpoly l) (pow_nonneg hJ _)) hm)
        (by positivity) (Real.exp_pos _).le
    _ = (jetConst n j ^ 5 * K) * (m * (Real.exp (σ / 2 * l) * Real.exp (σ / 2 * l))) := by ring
    _ = _ := by
      rw [← Real.exp_add, show σ / 2 * l + σ / 2 * l = σ * l by ring]

private theorem budget_enn {ι : Type*} {f : ι → ℝ} {M : ℝ} (h : SumBudget f M) :
    (∑' i, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal M := by
  rw [← ENNReal.ofReal_tsum_of_nonneg h.1 h.2.1]
  exact ENNReal.ofReal_le_ofReal h.2.2

private def KindIndex : Fin 5 → Type
  | 0 => PlaqAxes
  | 1 => PlaqAxes × ℕ × ℕ
  | _ => ℕ

private def kindEquiv : (Σ i, KindIndex i) ≃ WKind where
  toFun := fun
    | ⟨0, q⟩ => .plaq q
    | ⟨1, q, i, i'⟩ => .row q i i'
    | ⟨2, k⟩ => .cubic k
    | ⟨3, k⟩ => .quartic k
    | ⟨4, k⟩ => .loop k
  invFun := fun
    | .plaq q => ⟨0, q⟩
    | .row q i i' => ⟨1, q, i, i'⟩
    | .cubic k => ⟨2, k⟩
    | .quartic k => ⟨3, k⟩
    | .loop k => ⟨4, k⟩
  left_inv := by
    rintro ⟨i, x⟩
    fin_cases i <;> rfl
  right_inv := by intro t; cases t <;> rfl

private theorem tsum_kind (f : WKind → ℝ≥0∞) :
    (∑' t, f t) = (∑ q, f (.plaq q)) + (∑ q, ∑' i, ∑' i', f (.row q i i')) +
      (∑' k, f (.cubic k)) + (∑' k, f (.quartic k)) + (∑' k, f (.loop k)) := by
  rw [← kindEquiv.tsum_eq f, ENNReal.tsum_sigma' (fun x => f (kindEquiv x)), tsum_fintype]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((∑' q : PlaqAxes, f (.plaq q)) + ((∑' x : PlaqAxes × ℕ × ℕ, f (.row x.1 x.2.1 x.2.2))
    + ((∑' k, f (.cubic k)) + ((∑' k, f (.quartic k)) + (∑' k, f (.loop k)))))) = _
  simp only [ENNReal.tsum_prod', tsum_fintype]
  ac_rfl

private theorem row_budget {Gg : YM.Gauge} {R : PathData Gg} {clip : Clip} {σ C Λ : ℝ}
    (h : R.Bounds clip σ C Λ) (hC : 0 ≤ C) (q : PlaqAxes) (α : ℝ) :
    (∑' i, ∑' i', ENNReal.ofReal
      (termMagnitude R clip α (.row q i i') * Real.exp (σ * termLength R (.row q i i')))) ≤
      ENNReal.ofReal (C * C) := by
  let f (i : ℕ) := |(R.row q i).1| * Real.exp (σ * (R.row q i).2.length)
  have hf : (∑' i, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal C := budget_enn (h.rows q)
  calc
    _ ≤ ∑' i, ∑' i', ENNReal.ofReal (f i) * ENNReal.ofReal (f i') := by
      refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun i' => ?_
      rw [← ENNReal.ofReal_mul (show 0 ≤ f i by dsimp [f]; positivity)]
      apply ENNReal.ofReal_le_ofReal
      simp only [termMagnitude, termLength, Nat.cast_add, mul_add, Real.exp_add, f]
      have hp : 0 ≤ |(R.row q i).1| * |(R.row q i').1| := by positivity
      have hh := div_le_self hp (show (1 : ℝ) ≤ 2 by norm_num)
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by ring
    _ = (∑' i, ENNReal.ofReal (f i)) * ∑' i, ENNReal.ofReal (f i) := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hC]
      exact mul_le_mul' hf hf

private noncomputable def budgetConstant (clip : Clip) (σ C : ℝ) : ℝ :=
  Fintype.card Signed *
    (Fintype.card PlaqAxes * (|clip.direct| * Real.exp (σ * 4)) +
      Fintype.card PlaqAxes * (C * C) + C + C + 1)

private theorem all_budget {Gg : YM.Gauge} {R : PathData Gg} {clip : Clip} {σ C Λ α : ℝ}
    (h : R.Bounds clip σ C Λ) (hC : 0 ≤ C) (hα : 0 < α) (hΛ : Λ ≤ α) :
    (∑' t : Signed × WKind, ENNReal.ofReal
      (termMagnitude R clip α t.2 * Real.exp (σ * termLength R t.2))) ≤
      ENNReal.ofReal (budgetConstant clip σ C) := by
  classical
  simp only [ENNReal.tsum_prod', tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [budgetConstant, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  apply mul_le_mul_right
  rw [tsum_kind]
  have hTwo : (∑' k, ENNReal.ofReal
      (termMagnitude R clip α (.loop k) * Real.exp (σ * termLength R (.loop k)))) ≤ 1 := by
    simp only [termMagnitude, termLength, abs_of_nonneg (inv_nonneg.mpr hα.le), mul_assoc,
      ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), ENNReal.tsum_mul_left]
    calc
      _ ≤ ENNReal.ofReal α⁻¹ * ENNReal.ofReal Λ := mul_le_mul_right (budget_enn h.two) _
      _ ≤ ENNReal.ofReal α⁻¹ * ENNReal.ofReal α :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hΛ) _
      _ = 1 := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), inv_mul_cancel₀ hα.ne', ENNReal.ofReal_one]
  rw [ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_add (by positivity) hC, ENNReal.ofReal_add (by positivity) hC,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) (budget_enn h.three))
    (budget_enn h.four)) hTwo
  · simp [termMagnitude, termLength, nsmul_eq_mul]
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset PlaqAxes)) (fun q _ => row_budget h hC q α)

theorem proof (n : ℕ) (_h0 : T0c.Stmt) (h10 : T10_1.Stmt) : T10_2c1.Stmt n := by
  classical
  intro p _ b
  let P := p.profile p.first
  let σ := P.width
  have hσ : 0 < σ := P.width_pos
  obtain ⟨_, _, _, _, _, _, hscale⟩ := h10.2
  obtain ⟨h₁, h₁12, hloop⟩ := hscale 1 zero_lt_one
  choose K hK hterm using fun j => term_majorant n j σ hσ
  let M := budgetConstant P.clip σ P.paths
  refine ⟨σ / 4, fun j => K j * M, max h₁ (3 * ((G n).slopeConstant * Real.log b.val)),
    by positivity, ?_⟩
  intro c Cj hc hcs hCj F hF nn v i u w hu
  obtain ⟨hhat, hlo, hhi⟩ := scale F hu h10 h₁12 ((le_max_left ..).trans hF) ((le_max_right ..).trans hF)
  have hα : 0 < u.beta := by linarith only [hhat, hlo, h₁12]
  have hcap : (F.levels nn).clock.loopCap i ≤ u.beta := by
    simpa only [one_mul] using (hloop (F.levels nn) i u.beta hhat hlo hhi).2.2
  have hp := F.params nn i (Nat.le_of_lt hu.lt)
  have hclip : u.clip = P.clip := hu.lives.clip.trans (congrArg Stage.clip hp)
  have hb := hu.lives.valid.paths
  rw [hp, hclip] at hb
  refine ⟨term_dep _ _ _, ?_, ?_, ?_⟩
  · intro t U
    obtain ⟨B, _, hjet⟩ := term_jet (n := n) (j := 0)
    exact (hjet u.path u.clip u.beta t (wSupport u.path t) U).analytic.of_le le_top
  · rw [hclip]
    exact term_gauge _ _ _ hb
  · intro j
    apply le_trans (ENNReal.tsum_le_tsum fun t => hterm j u.path u.clip u.beta t c hc hcs)
    simp_rw [ENNReal.ofReal_mul (hK j), ENNReal.tsum_mul_left]
    apply le_trans _ (ENNReal.ofReal_le_ofReal (hCj j))
    rw [ENNReal.ofReal_mul (hK j)]
    exact mul_le_mul_right (by
      rw [hclip]
      exact all_budget hb P.paths_pos.le hα hcap) _

end Bridge.T10_2c1
