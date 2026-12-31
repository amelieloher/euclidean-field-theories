module

public import SigmaModel.Proofs.Tilt.Positive.RectangleMGF
public import SigmaModel.Proofs.Tilt.Positive.SquareTransfer
public import SigmaModel.Statements.Tilt.Upper

/-!
# The trimmed-square estimate for TiltPositive (P2:L5355–5375)
-/

public section

open Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltPositive

open Compact Stiff Cal Tilt Gap

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {j h b m : ℕ} {hj : j ≤ s.J} {A : Finset (Site 0 0)} {u : A × Fin s.n → ℝ}
  {i : Fin (s.J+1)} [NeZero (s.sideAt true i / s.mesh)]
  {o : s.LevelSite true (Fin.last s.J)}

theorem selected_upper (hb : 0 < b) (hR : 2*h ≤ s.sideAt true s.J)
    {t g : ℝ} (hg : 0 ≤ g)
    (hupper : ∀ J : Finset (s.LevelSite true (Fin.last s.J)),
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → Real.sqrt b ≤ siteDist x y) →
      logMGF E.P (fun z => ∑ x ∈ J, runTest hs j hj A u x z) t ≤
        (∑ x ∈ J, cumulantSum E.P (runTest hs j hj A u x) m t) + J.card*g)
    (F : Finset (Tile h b)) (x : ∀ a : Tile h b, trimmed o a 2) :
    logMGF E.P (fun z => ∑ a ∈ F, runTest hs j hj A u (x a) z) t ≤
      (∑ a ∈ F, cumulantSum E.P (runTest hs j hj A u (x a)) m t) +
        (Fintype.card (Tile h b) : ℝ)*g := by
  let J := F.image (fun a => (x a).val)
  have hcollar : 0 < collar b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hb))
  have hinj : Function.Injective (fun a => (x a).val) := by
    intro a d he
    by_contra hne
    have hh := TiltRectangleMoments.trimmed_dist o hR hne (x a).2 (x d).2
    change (x a).val = (x d).val at he
    rw [he] at hh
    simp [siteDist] at hh
    omega
  have hsep (y : _) (hy : y ∈ J) (z : _) (hz : z ∈ J) (hne : y ≠ z) :
      Real.sqrt b ≤ siteDist y z := by
    obtain ⟨a, -, rfl⟩ := mem_image.mp hy
    obtain ⟨d, -, rfl⟩ := mem_image.mp hz
    have hne' : a ≠ d := fun h => hne (congrArg (fun a => (x a).val) h)
    have h := TiltRectangleMoments.trimmed_dist o hR hne' (x a).2 (x d).2
    have hc : collar b ≤ siteDist (x a).val (x d).val := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hc : (J.card : ℝ) ≤ Fintype.card (Tile h b) :=
    by exact_mod_cast (card_image_le.trans (card_le_univ F) : J.card ≤ _)
  have h := (hupper J hsep).trans (add_le_add_right (mul_le_mul_of_nonneg_right hc hg) _)
  simp only [J, logMGF, sum_image (g := fun a => (x a).val) (fun _ _ _ _ he => hinj he)] at h ⊢
  exact h

theorem localTest_mem (hm : Measurable (energy (K := s.mesh) E.samplers (E.W r.t i) r.a₂ r.cut))
    (hB : GapAnnulus.Bounded (TiltRectangleMoments.vertexData r E i hm))
    (F : Finset (Site (s.sideAt true i/s.mesh) (s.sideAt true i/s.mesh)))
    (f : VArray s true i → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ y, |f y| ≤ M) :
    Measurable (localTest E r i F f) ∧ ∀ w, |localTest E r i F f w| ≤ M := by
  let κ := exteriorKernel hB F
  have he (w : VArray s true i) : localTest E r i F f w = ∫ y, f y ∂κ w := by
    unfold localTest
    show _ = ∫ y, f y ∂(TiltRectangleMoments.vertexData r E i hm).given F w
    rw [TiltRectangleMoments.vertexData_given]
  simp_rw [he]
  refine ⟨(hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable, fun w => ?_⟩
  have : IsProbabilityMeasure (κ w) := hB.isProbability_given F w
  have h := norm_integral_le_of_norm_le_const (μ := κ w) (f := f) (C := M)
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hM y)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h


theorem estimate_trims (hE : E.Valid r) (hij : i ≤ levelAt s j hj) (hbh : b ≤ h)
    (hb : 100 ≤ b) (hR : 2*h ≤ s.sideAt true s.J)
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (fixed : VArray s true i)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {C η K : ℝ} (hcmp : ConditionalComparison.{0} m C η K)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hm : Measurable (energy (K := s.mesh) E.samplers (E.W r.t i) r.a₂ r.cut))
    (hB : GapAnnulus.Bounded (TiltRectangleMoments.vertexData r E i hm))
    {a ℓ g κ B M ε : ℝ} (hℓ : 0 ≤ ℓ) (hg : 0 ≤ g) (hε : 0 ≤ ε) :
    let S := fun a : Tile h b => trimmed o a 2
    let R := fun a : Tile h b => vertexRectangle hs i o a
    let W := univ \ univ.biUnion R
    let ρT := T.map (Run.ωApp i)
    let ρ := E.P.map (Run.ωApp i)
    let π := fun a w => vertexGiven E r i (univ \ R a) (probPatch W w fixed)
    let Z := runTest hs j hj A u
    let Y := fun a x => localTest E r i (R a) (vertexTest E i j hj A u x)
    let ma := fun x k => moment E.P (Z x) k
    let mt := fun x => moment T (Z x) m
    let ra := fun a x k w => moment (π a w) (Y a x) k
    let f := fun x => max (mt x - ma x m) 0
    let N := (Fintype.card (Tile h b) : ℝ) * (b - 4*collar b : ℕ)^2
    let w := t^m/(m.factorial : ℝ)
    klDiv ρT ρ ≠ ∞ → (klDiv ρT ρ).toReal ≤ Fintype.card (Tile h b)*κ →
    (∀ a x, x ∈ S a → ∀ z, |vertexTest E i j hj A u x z - Y a x z| ≤ ℓ) →
    (∀ z, (Measure.pi fun b => (π b z).map (R b).restrict) ≤
      ENNReal.ofReal (Real.exp (Fintype.card (Tile h b)*a)) •
        (vertexGiven E r i W z).map (fun y b => (R b).restrict y)) →
    (∀ J : Finset (s.LevelSite true (Fin.last s.J)),
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → Real.sqrt b ≤ siteDist x y) →
      logMGF E.P (fun z => ∑ x ∈ J, Z x z) t ≤
        (∑ x ∈ J, cumulantSum E.P (Z x) m t) + J.card*g) →
    (∀ x, ma x (2*m+2) ≤ B) →
    (∀ z k, 1 ≤ k → k < m → (∑ a, ∑ x ∈ S a, |ra a x k z-ma x k|) / N ≤ ε) →
    (∀ z, (∑ a, ∑ x ∈ S a, ra a x (2*m+2) z) / N ≤ M) →
    (∑ a, ∑ x ∈ S a, |(∫ z, ra a x m z ∂ρT)-mt x|) / N ≤ ε →
    w * (∑ a, ∑ x ∈ S a, f x) ≤
      N * (g + κ + a + ℓ + (η+C*t^(m+1))*(1+M+B) + (K*m+w)*ε) := by
  classical
  intro S R W ρT ρ π Z Y ma mt ra f N w hkl hklb hlocal hdom hupper hma hlo hhi htop
  let v := TiltRectangleMoments.vertexData r E i hm
  let Q := fun a => completionKernel hB W (univ \ R a) fixed
  have hQ (a : Tile h b) : IsMarkovKernel (Q a) := completionKernel_markov hB _ _ _
  have hQe (a : Tile h b) (z : v.Array) : Q a z = π a z :=
    TiltRectangleMoments.vertexData_given r E i hm _ _
  have hρT : IsProbabilityMeasure ρT :=
    (Measure.isProbabilityMeasure_map_iff
      (TiltRectangleMoments.measurable_omegaApp i).aemeasurable).mpr inferInstance
  have := hE.2.2.2.1.1
  let B₀ := (∑ a, |u a|) * s.β ^ spinNu s.n 1
  have hYm (a : Tile h b) (x : s.LevelSite true (Fin.last s.J)) :
      Measurable (Y a x) ∧ ∀ z, |Y a x z| ≤ B₀ :=
    localTest_mem hm hB (R a) _ ((measurable_outputTest hE i j hj A u x).comp
      (output_measurable hE i)) _ (fun z => abs_outputTest_bound hE i j hj A u x
        (Cal.output E.samplers z))
  have hint (a : Tile h b) (x : s.LevelSite true (Fin.last s.J)) (k : ℕ) :
      Integrable (ra a x k) ρT := by
    have he : ra a x k = fun z => moment (Q a z) (Y a x) k := by
      funext z; rw [hQe]
    rw [he]
    refine EntropyKL.integrable_bounded ρT
      (((hYm a x).1.pow_const k).stronglyMeasurable.integral_kernel (κ := Q a)).measurable
      (M := B₀^k) (fun z => ?_)
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := Q a z) (C := B₀^k)
      (f := fun y => Y a x y ^ k) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hYm a x).2 y) _)
    simpa only [moment, probReal_univ, mul_one] using h
  let n := (b-4*collar b)^2
  have hn : 0 < n := by
    have hw' := TiltRectangleMoments.collar_eight_le hb
    exact pow_pos (by omega) _
  have hnS (a : Tile h b) : (S a).card = n :=
    TiltRectangleMoments.trimmed_card _ _ 2 (by change b ≤ s.sideAt true s.J; omega)
  have hM : (0 : ℝ) < Fintype.card (Tile h b) := by
    have hq : 0 < h/b := Nat.div_pos hbh (by omega)
    simp only [Tile, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    positivity
  have hN : 0 < N := mul_pos hM (by exact_mod_cast hn)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let c := η+C*t^(m+1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let L := fun a x => ∫ z, logMGF (π a z) (Y a x) t ∂ρT
  let U := fun (_ : Tile h b) x => cumulantSum E.P (Z x) m t
  let e := fun a x => c*(∫ z, (1 + ra a x (2*m+2) z + ma x (2*m+2)) ∂ρT) +
      K*(∫ z, ∑ k ∈ Icc 1 (m-1), |ra a x k z-ma x k| ∂ρT) +
      w*|(∫ z, ra a x m z ∂ρT)-mt x|
  have hpoint (a : Tile h b) (x : s.LevelSite true (Fin.last s.J)) :
      w*(mt x-ma x m) ≤ L a x-U a x+e a x := by
    have hh := hcmp (Run s true) v.Array v.Array E.P T ρT (Q a) (Z x) (Y a x)
      (measurable_runTest hs j hj A u x) (hYm a x).1 B₀ (abs_runTest_bound j hj A u x)
      (hYm a x).2 t ht ht₁
    dsimp only at hh
    simp_rw [hQe] at hh
    dsimp only [L, U, e, c, ra, ma, mt]
    linarith only [hh]
  have hnonneg (μ : Measure (VArray s true i)) (Y : VArray s true i → ℝ) :
      0 ≤ moment μ Y (2*m+2) :=
    integral_nonneg fun _ => (show Even (2*m+2) from ⟨m+1, by omega⟩).pow_nonneg _
  have he (a : Tile h b) (x : s.LevelSite true (Fin.last s.J)) : 0 ≤ e a x := by
    have h₁ : 0 ≤ ∫ z, (1 + ra a x (2*m+2) z + ma x (2*m+2)) ∂ρT :=
      integral_nonneg fun z => by
        have hp : 0 ≤ ma x (2*m+2) :=
          integral_nonneg fun _ => (show Even (2*m+2) from ⟨m+1, by omega⟩).pow_nonneg _
        exact add_nonneg (add_nonneg zero_le_one (hnonneg _ _)) hp
    have h₂ : 0 ≤ ∫ z, ∑ k ∈ Icc 1 (m-1), |ra a x k z-ma x k| ∂ρT :=
      integral_nonneg fun _ => sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [e]
    positivity
  have hsel (x : ∀ a : Tile h b, S a) :
      ∑ a ∈ univ.filter (fun a => 0 < mt (x a)-ma (x a) m), (L a (x a)-U a (x a)) ≤
        (Fintype.card (Tile h b) : ℝ)*(g+κ+a+ℓ) := by
    let F := univ.filter (fun a => 0 < mt (x a)-ma (x a) m)
    have h := log_mgf_localTests_le hE i j hj hij A u R fixed ρT hkl F
      (fun a => (x a).val) t ht.le ht₁ hℓ (fun a _ => hlocal a (x a) (x a).2) hm hB hdom
    have h' := selected_upper (E := E) (o := o) (by omega : 0 < b) hR hg hupper F x
    change (∑ a ∈ F, L a (x a)) ≤ _ at h
    change (∑ d ∈ F, (L d (x d)-U d (x d))) ≤ _
    rw [sum_sub_distrib]
    dsimp only [U]
    linarith only [h, h', hklb]
  have htile := tile_positive_sum S n hn hnS (fun x => mt x-ma x m) L U e w _
    (fun a x _ => he a x) (fun a x _ => hpoint a x) hsel
  have eN : N = (Fintype.card (Tile h b) : ℝ)*n := by simp [N, n]
  have herr := sum_rectangle_errors ρT S n m hnS ra ma mt (fun a x k _ => hint a x k)
    hε hc hK hw
    (fun z k hk hkm => (div_le_iff₀ hN).1 (hlo z k hk hkm) |>.trans_eq (by rw [eN]; ring))
    (fun z => (div_le_iff₀ hN).1 (hhi z) |>.trans_eq (by rw [eN]; ring))
    (fun _ x _ => hma x) ((div_le_iff₀ hN).1 htop |>.trans_eq (by rw [eN]; ring))
  rw [← eN] at herr
  change (∑ a, ∑ x ∈ S a, e a x) ≤ N*(c*(1+M+B)+(K*m+w)*ε) at herr
  refine htile.trans ?_
  change (n:ℝ) * ((Fintype.card (Tile h b) : ℝ)*(g+κ+a+ℓ)) + _ ≤ _
  calc
    _ ≤ (n:ℝ) * ((Fintype.card (Tile h b) : ℝ)*(g+κ+a+ℓ)) +
      N*(c*(1+M+B)+(K*m+w)*ε) := add_le_add_right herr _
    _ = _ := by
      rw [eN]
      dsimp only [c]
      ring

end SigmaModel.TiltPositive
