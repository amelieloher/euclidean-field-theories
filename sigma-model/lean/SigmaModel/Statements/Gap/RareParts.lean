module

public import SigmaModel.Statements.Gap.StripParts
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# u.gap.rare-halving in parts, P2:L5976–6026
m pairs of rings of width κ stand at steps of σ layers from both ends of the annulus. The
geometry of one pair is GapPairFactor, the probability that all pairs fail GapPairsFail, and
the estimate through one good pair the abstract GapRareStep.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- The sites which are revealed or prescribed around a strip system. -/
def Gap.stripOuter {w M : ℕ} [NeZero w] (K : ℕ) (R : Fin M → Rectangle w) (axis : Fin M → Bool)
    (V : Finset (Site w w)) : Finset (Site w w) :=
  Finset.univ \ (V ∪ Finset.univ.biUnion fun σ => ((R σ).normalBox (axis σ) K).sites)

/-- Layers of a ring are monotone. -/
theorem Gap.Rectangle.ring_mono {w : ℕ} (D : Rectangle w) {s b s' b' : ℕ} (h : s ≤ s')
    (h' : s'+b' ≤ s+b) : D.ring s' b' ⊆ D.ring s b := by
  have key : ∀ p q : ℕ, p ≤ q → (D.expand p).sites ⊆ (D.expand q).sites := by
    intro p q hpq x hx
    simp only [Rectangle.sites,Rectangle.expand,Finset.mem_image,Finset.mem_product,
      Finset.mem_range] at hx ⊢
    obtain ⟨z,⟨h1,h2⟩,rfl⟩ := hx
    refine ⟨(z.1+(q-p),z.2+(q-p)),⟨by omega,by omega⟩,?_⟩
    have hc : ((q-p:ℕ) : ZMod w) = (q : ZMod w)-(p : ZMod w) := Nat.cast_sub hpq
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Nat.cast_add,hc] <;>
      ring
  intro x hx
  simp only [Rectangle.ring,Finset.mem_sdiff] at hx ⊢
  exact ⟨key _ _ (by omega) hx.1,fun hx' => hx.2 (key _ _ (by omega) hx')⟩

/-- One pair of rings of width κ ≥ A₂ log r: the factorised density with an error at most
D₀ κ, and the separation of the layers between the rings from all sites outside, at cost one.
P2:L5982–5984, L5995–5999, L6012–6015. -/
def GapPairFactor.Stmt : Prop :=
  ∀ C c A α : ℝ, 0 < C → 0 < c → 1 ≤ A → 1 ≤ α → ∃ (D₀ A₂ : ℝ) (r₀ : ℕ), 0 < D₀ ∧ 1 ≤ A₂ ∧
    ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X), 3 ≤ v.w → v.increments C c →
    ∀ (D : Rectangle v.w) (r κ s t : ℕ), r₀ ≤ r → D.valid → D.longest+4*r ≤ v.w →
      (D.longest : ℝ) ≤ A*(r:ℝ)^α → A₂*Real.log r ≤ κ → 1 ≤ κ → 1000*κ ≤ r →
      r ≤ 20*s → s+κ+r/20 ≤ t → 20*(t+κ) ≤ 19*r →
      let R := D.ringStrips s t κ κ
      let V := D.ringCorners s t κ κ
      let U := stripOuter κ R ringAxis V
      let U₀ := fun σ => (R σ).outerStrips (ringAxis σ) κ
      let Yall := V ∪ Finset.univ.biUnion fun σ => (R σ).sites
      let I := D.ring (s+κ) (t-s-κ)
      let O := Finset.univ \ (I ∪ Yall)
      Disjoint Yall U ∧ (∀ σ, U₀ σ ⊆ U) ∧ Disjoint I Yall ∧
        Finset.univ \ ((D.expand r).sites \ D.sites) ⊆ U ∧
        Finset.univ \ ((D.expand r).sites \ D.sites) ⊆ O ∧
        interaction C c I O ≤ 1 ∧
        ∀ z : v.Array, |Real.log (v.conditionalDensity Yall U z /
          (v.density V z*∏ σ, v.conditionalDensity (R σ).sites (U₀ σ) z))| ≤ D₀*κ

/-- The strips of pair j, at σ(j+1) layers from both ends of the annulus. P2:L6001. -/
def Gap.Rectangle.pairStrips {w : ℕ} (D : Rectangle w) (l b σ κ j : ℕ) : Fin 8 → Rectangle w :=
  D.ringStrips (l+(j+1)*σ) (l+b-(j+1)*σ-κ) κ κ

/-- All pairs fail with probability at most e^(-s), as an event on the annulus. The number m of
pairs and the step B₁ depend on the fraction δ. P2:L5982–5987, L6001–6010. -/
def GapPairsFail.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X), F.regular →
    ∀ A α δ : ℝ, 1 ≤ A → 1 ≤ α → 0 < δ → δ ≤ 1 →
    ∃ (m B₁ : ℕ) (A₀ ε : ℝ) (r₀ : ℕ), 1 ≤ m ∧ 1 ≤ B₁ ∧ 0 < A₀ ∧ 0 < ε ∧
      ∀ j r, let v := F j
      r₀ ≤ r → ∀ D : Rectangle v.w, D.valid →
        D.longest+4*r ≤ v.w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
        ∀ l b : ℕ, r/4 ≤ l → l+b ≤ 3*r/4 → r/4 ≤ b →
        ∀ s : ℝ, A₀*Real.log r ≤ s → s ≤ ε*r →
          let κ := ⌊δ*s⌋₊
          let σ := B₁*⌈s⌉₊
          ∃ Bad : Set (D.ring l b → X), MeasurableSet Bad ∧
            marginal v.law (D.ring l b) Bad ≤ ENNReal.ofReal (Real.exp (-s)) ∧
            ∀ z : v.Array, (fun x : D.ring l b => z x) ∉ Bad → ∃ i < m, ∀ τ : Fin 8,
              ¬v.badSide (D.pairStrips l b σ κ i τ).sites
                ((D.pairStrips l b σ κ i τ).outerStrips (ringAxis τ) κ) z

/-- An event between two rings on one good pair, P2:L6012–6022. -/
theorem gapGoodPair_of (factor : GapPairFactor.Stmt) (step : GapRareStep.Stmt) :
    ∀ C c A α : ℝ, 0 < C → 0 < c → 1 ≤ A → 1 ≤ α →
    ∃ (C₀ A₂ : ℝ) (r₀ : ℕ), 0 < C₀ ∧ 1 ≤ A₂ ∧
    ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X), 3 ≤ v.w →
      v.increments C c →
    ∀ (D : Rectangle v.w) (r κ s t : ℕ), r₀ ≤ r → D.valid → D.longest+4*r ≤ v.w →
      (D.longest : ℝ) ≤ A*(r:ℝ)^α → A₂*Real.log r ≤ κ → 1 ≤ κ → 1000*κ ≤ r →
      r ≤ 20*s → s+κ+r/20 ≤ t → 20*(t+κ) ≤ 19*r →
    ∀ P : v.Sites, P ⊆ Finset.univ \ ((D.expand r).sites \ D.sites) → ∀ q : v.Array,
    ∀ Z : v.Sites, Z ⊆ D.ring (s+κ) (t-s-κ) → ∀ E : Set (Z → X), MeasurableSet E →
      (v.given P q {z | (fun x : Z => z x) ∈ E ∧ ∀ τ : Fin 8,
        ¬v.badSide (D.ringStrips s t κ κ τ).sites
          ((D.ringStrips s t κ κ τ).outerStrips (ringAxis τ) κ) z})^2 ≤
        ENNReal.ofReal (Real.exp (1+C₀*κ))*marginal v.law Z E := by
  intro C c A α hC hc hA hα
  obtain ⟨D₀,A₂,r₁,hD₀,hA₂,factor⟩ := factor C c A α hC hc hA hα
  obtain ⟨C₀,hC₀,step⟩ := step C c D₀ hC hc hD₀
  refine ⟨C₀,A₂,r₁,hC₀,hA₂,?_⟩
  intro X _ _ v hw3 hinc D r κ s t hr hD hw hlen hκA hκ1 hκr h1 h2 h3 P hP q Z hZ E hE
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := factor X v hw3 hinc D r κ s t hr hD hw hlen hκA hκ1 hκr h1 h2 h3
  exact step X v hinc κ hκ1 (fun τ => (D.ringStrips s t κ κ τ).sites)
    (fun τ => (D.ringStrips s t κ κ τ).outerStrips (ringAxis τ) κ) _ _ f1 f2 f7
    _ _ (Finset.disjoint_sdiff.mono_left Finset.subset_union_left) f3
    (Finset.sdiff_disjoint.mono_right Finset.subset_union_right)
    (by
      ext x; simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]
      tauto) f6 P (hP.trans f4) (hP.trans f5) q Z hZ E hE

/-- Halving of the rarity, P2:L6016–6026. -/
theorem assembleGapRareHalving (factor : GapPairFactor.Stmt) (fail : GapPairsFail.Stmt)
    (step : GapRareStep.Stmt) : GapRareHalving.Stmt := by
  intro X _ _ F hF A α hA hα
  have hreg := hF
  obtain ⟨Ci,ci,hCi,hci,hreg⟩ := hreg
  obtain ⟨C₀,A₂,r₁,hC₀,hA₂,pair⟩ := gapGoodPair_of factor step Ci ci A α hCi hci hA hα
  let δ := min 1 (1/(8*C₀))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hCδ : C₀*δ ≤ 1/8 := by
    calc C₀*δ ≤ C₀*(1/(8*C₀)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le
      _ = 1/8 := by field_simp
  obtain ⟨m,B₁,A₀,ε,r₂,hm,hB₁,hA₀,hε,fail⟩ := fail X F hF A α δ hA hα hδ hδ1
  let N := (m+1)*B₁
  have hN : 1 ≤ N := Nat.mul_pos (by omega) (by omega)
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  let A₃ := max A₀ (max ((A₂+1)/δ) 16)
  let ε₁ := min ε (1/(4000*N))
  have hε₁ : 0 < ε₁ := lt_min hε (by positivity)
  let r₀ := max (max r₁ r₂) (max (4000*N) (3*m+4))
  refine ⟨N,A₃,ε₁,by linarith,lt_max_of_lt_left hA₀,hε₁,r₀,?_,?_⟩
  · exact le_trans (by omega) ((le_max_right _ _).trans (le_max_right _ _))
  intro j r hr D hD hw hlen S T hS hT q l b hl hlb hb s hs1 hs2 π ρ
  have hr1 : r₁ ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hr2 : r₂ ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hr3 : 4000*N ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr4 : 3*m+4 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hr3' : (4000:ℝ)*N ≤ r := by exact_mod_cast hr3
  have hr4' : (3:ℝ)*m+4 ≤ r := by exact_mod_cast hr4
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hrpos : (0:ℝ) < r := by linarith
  have hlog : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le hrpos]
    have := Real.exp_one_lt_three; linarith
  have hs16 : 16*Real.log r ≤ s :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (by linarith)).trans hs1
  have hsA₀ : A₀*Real.log r ≤ s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs1
  have hsδ : (A₂+1)/δ*Real.log r ≤ s :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by linarith)).trans hs1
  have hs0 : 0 < s := by linarith
  have hsε : s ≤ ε*r := hs2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hrpos.le)
  have hsN : 4000*N*s ≤ r := by
    have h1 := hs2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hrpos.le)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at h1
    linarith
  let κ := ⌊δ*s⌋₊
  let σ := B₁*⌈s⌉₊
  let k := (m+1)*σ
  have hκs : (κ:ℝ) ≤ δ*s := Nat.floor_le (by positivity)
  have hκs' : (κ:ℝ) ≤ s := hκs.trans (mul_le_of_le_one_left hs0.le hδ1)
  have hκA : A₂*Real.log r ≤ κ := by
    have h1 : δ*s < κ+1 := Nat.lt_floor_add_one _
    have h2 : (A₂+1)*Real.log r ≤ δ*s := by
      have := mul_le_mul_of_nonneg_left hsδ hδ.le
      calc (A₂+1)*Real.log r = δ*((A₂+1)/δ*Real.log r) := by field_simp
        _ ≤ _ := this
    nlinarith
  have hκ1 : 1 ≤ κ := by
    have : (1:ℝ) ≤ κ := by nlinarith
    exact_mod_cast this
  have hceil : (⌈s⌉₊:ℝ) < s+1 := Nat.ceil_lt_add_one hs0.le
  have hκσ : κ ≤ σ := by
    have h1 : (κ:ℝ) ≤ ⌈s⌉₊ := hκs'.trans (Nat.le_ceil _)
    have h2 : κ ≤ ⌈s⌉₊ := by exact_mod_cast h1
    exact h2.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hkN : k = N*⌈s⌉₊ := by simp only [k,σ,N]; ring
  have hkr : (k:ℝ) ≤ N*(s+1) := by
    rw [hkN]; push_cast
    exact mul_le_mul_of_nonneg_left hceil.le (by linarith)
  have hk2000 : 2000*k ≤ r := by
    have : (2000:ℝ)*k ≤ r := by nlinarith
    exact_mod_cast this
  have hκ1000 : 1000*κ ≤ r := by
    have h1 : κ ≤ k := hκσ.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  refine ⟨k,by omega,?_,?_⟩
  · exact hkr
  intro p hp E hE hEρ
  obtain ⟨Bad,hBad,hBadρ,hgood⟩ :=
    fail j r hr2 D hD hw hlen l b hl hlb hb s hsA₀ hsε
  have hBadπ := hp Bad hBad hBadρ
  have hPann : S ∪ T ⊆ Finset.univ \ ((D.expand r).sites \ D.sites) := by
    intro x hx
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_and,not_not]
    intro hx'
    rcases Finset.mem_union.mp hx with h | h
    · exact hS h
    · exact absurd hx' (Finset.disjoint_left.mp hT h)
  -- one good pair
  have one : ∀ i < m, π {z | (fun x : D.ring (l+k) (b-2*k) => z x) ∈ E ∧ ∀ τ : Fin 8,
      ¬(F j).badSide (D.pairStrips l b σ κ i τ).sites
        ((D.pairStrips l b σ κ i τ).outerStrips (ringAxis τ) κ) z} ≤
        ENNReal.ofReal (Real.exp (1/2-3*s/16)) := by
    intro i hi
    have hiσ : (i+1)*σ+σ ≤ k := by
      have : (i+1+1)*σ ≤ (m+1)*σ := Nat.mul_le_mul_right _ (by omega)
      calc (i+1)*σ+σ = (i+1+1)*σ := by ring
        _ ≤ k := this
    have h := pair X (F j) (hreg j).1 (hreg j).2.1 D r κ
      (l+(i+1)*σ) (l+b-(i+1)*σ-κ) hr1 hD hw hlen hκA hκ1 hκ1000 (by omega) (by omega) (by omega)
      (S ∪ T) hPann q (D.ring (l+k) (b-2*k)) (D.ring_mono (by omega) (by omega)) E hE
    have h2 : ENNReal.ofReal (Real.exp (1+C₀*κ))*marginal (F j).law (D.ring (l+k) (b-2*k)) E ≤
        ENNReal.ofReal (Real.exp (1/2-3*s/16))^2 := by
      refine (mul_le_mul_right hEρ _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_pow (Real.exp_nonneg _),
        ← Real.exp_add,← Real.exp_nat_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h3 : C₀*κ ≤ s/8 := by
        calc C₀*κ ≤ C₀*(δ*s) := mul_le_mul_of_nonneg_left hκs hC₀.le
          _ = (C₀*δ)*s := by ring
          _ ≤ 1/8*s := mul_le_mul_of_nonneg_right hCδ hs0.le
          _ = s/8 := by ring
      push_cast; linarith
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (h.trans h2)
  have meas : ∀ Z : (F j).Sites, Measurable fun (z : (F j).Array) (x : Z) => z x := fun Z =>
    Measurable.of_eval fun x => measurable_pi_apply x.1
  rw [marginal,Measure.map_apply (meas _) hE]
  rw [marginal,Measure.map_apply (meas _) hBad] at hBadπ
  let G : ℕ → Set (F j).Array := fun i => {z | (fun x : D.ring (l+k) (b-2*k) => z x) ∈ E ∧
    ∀ τ : Fin 8, ¬(F j).badSide (D.pairStrips l b σ κ i τ).sites
      ((D.pairStrips l b σ κ i τ).outerStrips (ringAxis τ) κ) z}
  have cover : (fun (z : (F j).Array) (x : D.ring (l+k) (b-2*k)) => z x) ⁻¹' E ⊆
      ((fun (z : (F j).Array) (x : D.ring l b) => z x) ⁻¹' Bad) ∪
        ⋃ i ∈ Finset.range m, G i := by
    intro z hz
    by_cases hzB : (fun x : D.ring l b => z x) ∈ Bad
    · exact .inl hzB
    · obtain ⟨i,hi,h⟩ := hgood z hzB
      exact .inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hi)) ⟨hz,h⟩)
  refine (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add hBadπ ?_))
  refine (measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i hi => one i (Finset.mem_range.mp hi)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast m,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (1/2-3*s/16) ≤ 3*(r:ℝ)^(-3:ℝ) := by
    calc Real.exp (1/2-3*s/16) ≤ Real.exp (1+Real.log r*(-3)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1*(r:ℝ)^(-3:ℝ) := by rw [Real.exp_add,Real.rpow_def_of_pos hrpos]
      _ ≤ _ := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
  have h2 : (r:ℝ)^(-3:ℝ)*r = (r:ℝ)^(-2:ℝ) := by
    rw [← Real.rpow_add_one hrpos.ne']; norm_num
  calc (m:ℝ)*Real.exp (1/2-3*s/16) ≤ m*(3*(r:ℝ)^(-3:ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = (r:ℝ)^(-3:ℝ)*(3*m) := by ring
    _ ≤ (r:ℝ)^(-3:ℝ)*r := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := h2

end SigmaModel
