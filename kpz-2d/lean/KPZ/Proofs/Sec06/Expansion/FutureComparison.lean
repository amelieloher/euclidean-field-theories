module

public import KPZ.Proofs.Sec06.Expansion.FreeBlocks
public import KPZ.Proofs.Sec06.Futures.ProfileKernel
import KPZ.Proofs.Sec06.Expansion.BlockIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

/-! The two-future row comparison in the lifted Gaussian reference law
(Step 4 of the proof of Theorem 6.4), for general tests. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Futures Trial

/-- Joint parameter measurability for a represented signed row applied to
the sections of a bounded measurable test. -/
public theorem represented_joint_slice {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {F : (C → ℝ) → A → ℝ} (hF : Represented F)
    {f : B × C → ℝ} (hf : Measurable f) {U : ℝ} (hU : ∀ z, |f z| ≤ U) :
    Measurable (fun p : B × A => F (fun y => f (p.1,y)) p.2) := by
  obtain ⟨κ,ρ,_,_,he⟩ := hF
  let g (z : (B × A) × C) := f (z.1.1,z.2)
  have hg : Measurable g := hf.comp (measurable_fst.fst.prodMk measurable_snd)
  let κ' : Kernel (B × A) C := κ.comap Prod.snd measurable_snd
  let ρ' : Kernel (B × A) C := ρ.comap Prod.snd measurable_snd
  have heq (p : B × A) :
      F (fun y => f (p.1,y)) p.2 =
        (∫ y, g (p,y) ∂κ' p) -
        ∫ y, g (p,y) ∂ρ' p := by
    dsimp only [κ',ρ']
    rw [Kernel.comap_apply,Kernel.comap_apply]
    exact he _ (hf.comp (measurable_const.prodMk measurable_id)) ⟨U,fun y => hU (p.1,y)⟩ p.2
  simp_rw [heq]
  exact (hg.stronglyMeasurable.integral_kernel_prod_right' (κ := κ')).measurable.sub
    (hg.stronglyMeasurable.integral_kernel_prod_right' (κ := ρ')).measurable

/-- The two inequalities propagated through a pair of trial rows at
normalized base time one. -/
@[expose] public def TrialRowsClose {n q : ℕ} (T : ℝ) (l L : ℝ≥0∞)
    (F G : ((Fin n → Plane) → ℝ) → (Fin (n+2*q) → Plane) → ℝ) (C ε : ℝ) : Prop :=
  ∀ {f g : (Fin n → Plane) → ℝ}, Measurable f → Measurable g →
    IsPeriodicTest l f → IsPeriodicTest L g → ∀ U, 0 < U →
    (∀ y, |f y| ≤ U) → (∀ y, |g y| ≤ U) →
      (∀ z, |F f z| ≤ C * U ∧ |G g z| ≤ C * U) ∧
      (∫ z, |F f z-G g z| ∂freeTupleLaw (n+2*q) (1+T)) ≤
        C * ((∫ y, |f y-g y| ∂freeTupleLaw n 1) + U*ε)

/-- Propagation of the comparison through the output operator at a fixed
pair of insertion degrees. The test can couple the entire output tuple. -/
public theorem futureProfileRow_L1 {η : Mollifier} {d e : ℝ} {l L : ℝ≥0∞}
    {D₁ D₂ : ℕ → ℝ} {T : ℝ} (hT : 0 ≤ T) {n₀ n₁ n₂ q₁ q₂ r₁ r₂ a : ℕ} (ha : q₁+q₂ ≤ a)
    {C₁ C₂ ε : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hR₁ : TrialRowsClose (n := n₁) (q := q₁) T l L
      (fun f Z => profileTrialTest η d l 1 D₁ f q₁ T r₁ Z)
      (fun f Z => profileTrialTest η e L 1 D₁ f q₁ T r₁ Z) C₁ ε)
    (hR₂ : TrialRowsClose (n := n₂) (q := q₂) T l L
      (fun f Z => profileTrialTest η d l 1 D₂ f q₂ T r₂ Z)
      (fun f Z => profileTrialTest η e L 1 D₂ f q₂ T r₂ Z) C₂ ε)
    (hP₂ : Represented (fun f Z => profileTrialTest η d l 1 D₂ (n := n₂) f q₂ T r₂ Z))
    (hQ₂ : Represented (fun f Z => profileTrialTest η e L 1 D₂ (n := n₂) f q₂ T r₂ Z))
    (hP₁ : Represented (fun f Z => profileTrialTest η d l 1 D₁ (n := n₁) f q₁ T r₁ Z))
    (hQ₁ : Represented (fun f Z => profileTrialTest η e L 1 D₁ (n := n₁) f q₁ T r₁ Z))
    {f g : (Fin (n₀+n₁+n₂) → Plane) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hp : IsPeriodicTest l f) (hq : IsPeriodicTest L g) {U : ℝ} (hU : 0 < U)
    (hbf : ∀ y, |f y| ≤ U) (hbg : ∀ y, |g y| ≤ U) :
    let F := futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f
    let G := futureProfileRow η e L D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha g
    let μ := (freeTupleLaw n₀ (1+T)).prod ((freeTupleLaw n₁ 1).prod (freeTupleLaw n₂ 1))
    (∀ X, |F X| ≤ C₁*C₂*U ∧ |G X| ≤ C₁*C₂*U) ∧
    (∫ X, |F X-G X| ∂freeTupleLaw (n₀+n₁+n₂+2*a) (1+T)) ≤
      C₁*C₂*((∫ Y, |f (joinBlocks Y)-g (joinBlocks Y)| ∂μ) + 2*U*ε) := by
  dsimp only
  let X := Fin n₀ → Plane
  let Y₁ := Fin n₁ → Plane
  let Y₂ := Fin n₂ → Plane
  let Z₁ := Fin (n₁+2*q₁) → Plane
  let Z₂ := Fin (n₂+2*q₂) → Plane
  let fInner (x : X) (y : Y₁) (z : Z₂) :=
    profileTrialTest η d l 1 D₂ (fun yy => f (joinBlocks (x,y,yy))) q₂ T r₂ z
  let gInner (x : X) (y : Y₁) (z : Z₂) :=
    profileTrialTest η e L 1 D₂ (fun yy => g (joinBlocks (x,y,yy))) q₂ T r₂ z
  have hm₂ (x : X) (y : Y₁) : Measurable (fun yy : Y₂ => joinBlocks (x,y,yy)) :=
    (measurable_joinBlocks _ _ _).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  have h₂ (x : X) (y : Y₁) := hR₂ (hf.comp (hm₂ x y)) (hg.comp (hm₂ x y))
    (periodic_joinBlocks_second hp x y) (periodic_joinBlocks_second hq x y)
    U hU (fun _ => hbf _) (fun _ => hbg _)
  have hj : Measurable (fun z : (X × Y₁) × Y₂ => joinBlocks (z.1.1,z.1.2,z.2)) :=
    (measurable_joinBlocks _ _ _).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  have hfInner : Measurable (fun z : X × (Y₁ × Z₂) => fInner z.1 z.2.1 z.2.2) :=
    (represented_joint_slice hP₂ (hf.comp hj) (fun z => hbf (joinBlocks (z.1.1,z.1.2,z.2)))).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have hgInner : Measurable (fun z : X × (Y₁ × Z₂) => gInner z.1 z.2.1 z.2.2) :=
    (represented_joint_slice hQ₂ (hg.comp hj) (fun z => hbg (joinBlocks (z.1.1,z.1.2,z.2)))).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have h₁ (x : X) (z : Z₂) :
      let u := fun y => fInner x y z
      let v := fun y => gInner x y z
      (∀ Y, |profileTrialTest η d l 1 D₁ u q₁ T r₁ Y| ≤ C₁*(C₂*U) ∧
        |profileTrialTest η e L 1 D₁ v q₁ T r₁ Y| ≤ C₁*(C₂*U)) ∧
      (∫ Y, |profileTrialTest η d l 1 D₁ u q₁ T r₁ Y -
          profileTrialTest η e L 1 D₁ v q₁ T r₁ Y| ∂freeTupleLaw (n₁+2*q₁) (1+T)) ≤
        C₁*((∫ y, |fInner x y z-gInner x y z| ∂freeTupleLaw n₁ 1) + C₂*U*ε) := by
    dsimp only
    have hh : Measurable (fun y : Y₁ => (x,y,z)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    apply hR₁ (hfInner.comp hh) (hgInner.comp hh) _ _ (C₂*U) (mul_pos hC₂ hU)
      (fun y => ((h₂ x y).1 z).1) (fun y => ((h₂ x y).1 z).2)
    · intro β hβ Y
      have hh' (yy : Y₂) : f (joinBlocks (x,Y+β,yy)) = f (joinBlocks (x,Y,yy)) :=
        periodic_joinBlocks_first hp x yy β hβ Y
      exact congrArg (fun ff => profileTrialTest η d l 1 D₂ ff q₂ T r₂ z) (funext hh')
    · intro β hβ Y
      have hh' (yy : Y₂) : g (joinBlocks (x,Y+β,yy)) = g (joinBlocks (x,Y,yy)) :=
        periodic_joinBlocks_first hq x yy β hβ Y
      exact congrArg (fun ff => profileTrialTest η e L 1 D₂ ff q₂ T r₂ z) (funext hh')
  let R (p : X × (Z₁ × Z₂)) :=
    profileTrialTest η d l 1 D₁ (fun y => fInner p.1 y p.2.2) q₁ T r₁ p.2.1
  let S (p : X × (Z₁ × Z₂)) :=
    profileTrialTest η e L 1 D₁ (fun y => gInner p.1 y p.2.2) q₁ T r₁ p.2.1
  let hpres := freeTupleLaw_blocks (a := n₀) (b := n₁+2*q₁) (c := n₂+2*q₂)
    (n := n₀+n₁+n₂+2*a) (by linarith : 0 < 1+T) (by omega)
  let π := fun Z : Fin (n₀+n₁+n₂+2*a) → Plane =>
    ((block (n := n₀) (o := 0) (by omega) Z),
     (block (n := n₁+2*q₁) (o := n₀) (by omega) Z),
     (block (n := n₂+2*q₂) (o := n₀+n₁+2*q₁) (by omega) Z))
  have hπeq : π = (fun Z => (block (n := n₀) (o := 0) (by omega) Z,
    block (n := n₁+2*q₁) (o := n₀) (by omega) Z,
    block (n := n₂+2*q₂) (o := n₀+(n₁+2*q₁)) (by omega) Z)) := by
    funext Z
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    exact congrArg Z (Fin.ext (by change n₀+n₁+2*q₁+i.val = n₀+(n₁+2*q₁)+i.val; omega))
  have hπ : MeasurePreserving π (freeTupleLaw (n₀+n₁+n₂+2*a) (1+T))
      ((freeTupleLaw n₀ (1+T)).prod
        ((freeTupleLaw (n₁+2*q₁) (1+T)).prod (freeTupleLaw (n₂+2*q₂) (1+T)))) :=
    hπeq ▸ hpres
  have e₁ (Z : Fin (n₀+n₁+n₂+2*a) → Plane) : R (π Z) =
      futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f Z := rfl
  have e₂ (Z : Fin (n₀+n₁+n₂+2*a) → Plane) : S (π Z) =
      futureProfileRow η e L D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha g Z := rfl
  have hRB (p : X × (Z₁ × Z₂)) := (h₁ p.1 p.2.2).1 p.2.1
  constructor
  · intro Z
    rw [← e₁, ← e₂, mul_assoc]
    exact hRB (π Z)
  · have hs : 0 < 1+T := by linarith only [hT]
    let _ := freeTupleLaw_probability hs n₀
    let _ := freeTupleLaw_probability hs (n₁+2*q₁)
    let _ := freeTupleLaw_probability hs (n₂+2*q₂)
    let _ := freeTupleLaw_probability one_pos n₁
    let _ := freeTupleLaw_probability one_pos n₂
    have hm : Measurable (fun p : X × (Z₁ × Z₂) =>
        ((p.1,p.2.2),p.2.1)) :=
      (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
    have hswap : Measurable (fun p : (X × Z₂) × Y₁ => (p.1.1,p.2,p.1.2)) :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
    have hR : Measurable R :=
      (represented_joint_slice hP₁ (hfInner.comp hswap)
        (fun p => ((h₂ p.1.1 p.2).1 p.1.2).1)).comp hm
    have hS : Measurable S :=
      (represented_joint_slice hQ₁ (hgInner.comp hswap)
        (fun p => ((h₂ p.1.1 p.2).1 p.1.2).2)).comp hm
    have hJ := measurable_joinBlocks n₀ n₁ n₂
    have h := blockIntegral_bound (freeTupleLaw n₀ (1+T))
      (freeTupleLaw (n₁+2*q₁) (1+T)) (freeTupleLaw (n₂+2*q₂) (1+T))
      (freeTupleLaw n₁ 1) (freeTupleLaw n₂ 1)
      (continuous_abs.measurable.comp (hR.sub hS)) (continuous_abs.measurable.comp (hfInner.sub hgInner))
      (continuous_abs.measurable.comp ((hf.comp hJ).sub (hg.comp hJ)))
      ⟨2*(C₁*(C₂*U)),fun p => (abs_abs _).trans_le ((abs_sub _ _).trans
        ((add_le_add (hRB p).1 (hRB p).2).trans_eq (by ring)))⟩
      ⟨2*(C₂*U),fun p => (abs_abs _).trans_le ((abs_sub _ _).trans
        ((add_le_add ((h₂ p.1 p.2.1).1 p.2.2).1 ((h₂ p.1 p.2.1).1 p.2.2).2).trans_eq (by ring)))⟩
      ⟨2*U,fun p => (abs_abs _).trans_le ((abs_sub _ _).trans
        ((add_le_add (hbf _) (hbg _)).trans_eq (by ring)))⟩
      hC₁.le (fun x z => (h₁ x z).2) (fun x y => (h₂ x y).2)
    have hmDiff : Measurable (fun p => |R p-S p|) := continuous_abs.measurable.comp (hR.sub hS)
    have hmap := integral_map (μ := freeTupleLaw (n₀+n₁+n₂+2*a) (1+T))
      hπ.measurable.aemeasurable hmDiff.aestronglyMeasurable
    rw [hπ.map_eq] at hmap
    change (∫ p, |R p - S p| ∂_) = ∫ Z, |R (π Z)-S (π Z)| ∂_ at hmap
    simp_rw [e₁,e₂] at hmap
    rw [← hmap]
    refine h.trans_eq ?_
    simp only [Function.comp_apply,Pi.sub_apply]
    ring

end KPZ.Expansion
