module

public import SigmaModel.Proofs.Screen.Wave.CutIdentity
public import SigmaModel.Statements.Bg.Forms.Mixed
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compression of the Hodge form for `ScreenWaveLayer`
In L5983 the cutoff preserves the joint form domain. The cross term of the compressed form
is the negative directed bond coupling.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENat

namespace SigmaModel.ScreenWaveProof

open FormCalc Bg

variable {ι : Type} [Fintype ι] {n : ℕ}

theorem pair_smooth (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (pairPotential β c g) := by
  have hb (x y : ι) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun u : ι → Amb n => ⟪u x, u y⟫_ℝ) :=
    (contDiff_apply ℝ (Amb n) x).inner ℝ (contDiff_apply ℝ (Amb n) y)
  have hg (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ι → Amb n => ⟪g x, u x⟫_ℝ) :=
    contDiff_const.inner ℝ (contDiff_apply ℝ (Amb n) x)
  unfold pairPotential
  fun_prop

theorem hodge_graph_dense {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) :
    Dense {v : FormSp ℂ (expLaw U) 1 |
      ∃ d : PairSp ℂ (expLaw U) 0, WithLp.toLp 2 (v, d) ∈ hodgeGraph ℂ (expLaw U) w 0} := by
  let := Codifferential.finite_expLaw hU.continuous
  apply (SmoothFormDense.proof ℂ ι n 1 (expLaw U)).mono
  rintro _ ⟨a, rfl⟩
  refine ⟨WithLp.toLp 2 (cls (expLaw U) (a.codiff U w), cls (expLaw U) (a.ext w)), ?_⟩
  exact ⟨(SmoothFormCodiff.proof ℂ ι n 0 U hU w a).2,
    ((SmoothFormClass.proof ℂ ι n 1 a w).2.2 (expLaw U)).2.2⟩

private theorem hodge_pair_unique {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    {v : FormSp ℂ (expLaw U) 1} {d e : PairSp ℂ (expLaw U) 0}
    (hd : WithLp.toLp 2 (v, d) ∈ hodgeGraph ℂ (expLaw U) w 0)
    (he : WithLp.toLp 2 (v, e) ∈ hodgeGraph ℂ (expLaw U) w 0) : d = e := by
  have hzero : WithLp.toLp 2 (0, d - e) ∈ hodgeGraph ℂ (expLaw U) w 0 := by
    have hdiff := (hodgeGraph ℂ (expLaw U) w 0).sub_mem hd he
    have heq : WithLp.toLp 2 (v, d) - WithLp.toLp 2 (v, e) =
        WithLp.toLp 2 (0, d - e) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (sub_self v) rfl
    rwa [heq] at hdiff
  obtain ⟨hf, hT⟩ := hzero
  have hfst : (d - e).fst = 0 := by
    apply Dense.eq_zero_of_inner_left ℂ (ExtGraphClosed.proof ℂ ι n 0 U hU w).2.1
    rintro y ⟨z, hz⟩
    simpa using (hf (WithLp.toLp 2 (y, z)) hz)
  have hsnd : (d - e).snd = 0 := (ExtGraphClosed.proof ℂ ι n 1 U hU w).1 _ hT
  exact sub_eq_zero.mp ((WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)))

variable (s : Set ι) (β h : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)

private noncomputable abbrev energyGraph :=
  hodgeGraph ℂ (expLaw (pairPotential β c g)) (fun _ => h / √β) 0

private def CutoffEnergyIdentity (β : ℝ) (c : ι → ι → ℝ) (w : ι → ℝ)
    (Φ : (Fin 1 → ι) → ℝ) (U : (ι → Amb n) → ℝ) : Prop :=
  let ν := expLaw U
  ∀ (V V₁ V₂ : FormSp ℂ ν 1) (f : FormSp ℂ ν 0) (T : FormSp ℂ ν 2),
    GraphAdjoint (extGraph ℂ ν w 0) V f → WithLp.toLp 2 (V, T) ∈ extGraph ℂ ν w 1 →
    IsLabelMul Φ V V₁ → IsLabelMul (fun l => Φ l ^ 2) V V₂ →
    ∃ (f₁ f₂ : FormSp ℂ ν 0) (T₁ T₂ : FormSp ℂ ν 2),
      GraphAdjoint (extGraph ℂ ν w 0) V₁ f₁ ∧
      WithLp.toLp 2 (V₁, T₁) ∈ extGraph ℂ ν w 1 ∧
      GraphAdjoint (extGraph ℂ ν w 0) V₂ f₂ ∧
      WithLp.toLp 2 (V₂, T₂) ∈ extGraph ℂ ν w 1 ∧
      RCLike.re ⟪f₂, f⟫_ℂ + RCLike.re ⟪T₂, T⟫_ℂ =
        ‖f₁‖ ^ 2 + ‖T₁‖ ^ 2 - cutoffError β c w Φ V

private theorem pair_cutoff_identity (hloc : LocalisationPair.Stmt)
    (hn : 2 ≤ n) (hc : ∀ x y, c x y = c y x) {w : ι → ℝ} (hw : ∀ x, w x ≠ 0)
    {Φ : (Fin 1 → ι) → ℝ} (hΦ : ∀ (σ : Equiv.Perm (Fin 1)) l, Φ (l ∘ σ) = Φ l) :
    CutoffEnergyIdentity β c w Φ (pairPotential β c g) := by
  have hpot : (fun u => pairPotential β c g u + 0) = pairPotential β c g := by
    funext u
    exact add_zero _
  rw [← hpot]
  exact hloc ℂ ι n 0 hn β c g (fun _ => 0) ∅ hc contDiff_const
    (fun _ _ _ => rfl) w hw Φ hΦ (fun _ hx => hx.elim)

open Classical in
private theorem projected_energy (hloc : LocalisationPair.Stmt)
    (hn : 2 ≤ n) (hβ : 0 < β) (hh : 1 ≤ h) (hc : ∀ x y, c x y = c y x)
    (W : energyGraph (n := n) β h c g) :
    ∃ d, WithLp.toLp 2 ((retained s).starProjection W.val.fst, d) ∈ energyGraph β h c g ∧
      (⟪d, W.val.snd⟫_ℂ).re = ‖d‖ ^ 2 -
        (⟪W.val.fst, coupling _ (cutWeight s h c) W.val.fst⟫_ℂ).re := by
  let Φ : (Fin 1 → ι) → ℝ := fun l => if l 0 ∈ s then 1 else 0
  have hΦ (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ι) : Φ (l ∘ σ) = Φ l := by
    have hs : σ 0 = 0 := Subsingleton.elim _ _
    simp [Φ, hs]
  have hw (x : ι) : h / √β ≠ 0 :=
    (div_pos (lt_of_lt_of_le zero_lt_one hh) (Real.sqrt_pos.mpr hβ)).ne'
  let r := (retained s).starProjection W.val.fst
  have hp : IsLabelMul Φ W.val.fst r := retained_label_mul s _
  have hp' : IsLabelMul (fun l => Φ l ^ 2) W.val.fst r := by
    have he (l : Fin 1 → ι) : Φ l ^ 2 = Φ l := by
      by_cases hl : l 0 ∈ s <;> simp [Φ, hl]
    simpa only [he] using hp
  have hloc' := pair_cutoff_identity β c g hloc hn hc hw hΦ
  obtain ⟨f₁, f₂, T₁, T₂, hf₁, hT₁, hf₂, hT₂, he⟩ :=
    hloc' W.val.fst r r W.val.snd.fst W.val.snd.snd W.property.1 W.property.2 hp hp'
  let d₁ : PairSp ℂ (expLaw (pairPotential β c g)) 0 := WithLp.toLp 2 (f₁, T₁)
  let d₂ : PairSp ℂ (expLaw (pairPotential β c g)) 0 := WithLp.toLp 2 (f₂, T₂)
  have hd₁ : WithLp.toLp 2 (r, d₁) ∈ energyGraph β h c g := ⟨hf₁, hT₁⟩
  have hd₂ : WithLp.toLp 2 (r, d₂) ∈ energyGraph β h c g := ⟨hf₂, hT₂⟩
  have hd : d₂ = d₁ := hodge_pair_unique (pair_smooth β c g) _ hd₂ hd₁
  refine ⟨d₁, hd₁, ?_⟩
  rw [cutoff_eq_coupling s hβ h c hc] at he
  simp only [RCLike.re_to_complex] at he
  have hpair : (⟪d₂, W.val.snd⟫_ℂ).re = ‖d₁‖ ^ 2 -
      (⟪W.val.fst, coupling _ (cutWeight s h c) W.val.fst⟫_ℂ).re := by
    simp only [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2, Complex.add_re]
    exact he
  rwa [hd] at hpair

/-- Label projections preserve the joint domain, and the mixed part is the bond coupling. -/
theorem hodge_cutoff (hloc : LocalisationPair.Stmt)
    (hn : 2 ≤ n) (hβ : 0 < β) (hh : 1 ≤ h) (hc : ∀ x y, c x y = c y x) :
    let G := hodgeGraph ℂ (expLaw (pairPotential β c g)) (fun _ => h / √β) 0
    (∀ w ∈ G, ∃ d, WithLp.toLp 2 ((retained s).starProjection w.fst, d) ∈ G) ∧
    (∀ w ∈ G, ∀ m ∈ G,
      w.fst ∈ retained s → m.fst ∈ (retained s)ᗮ →
      (⟪w.snd, m.snd⟫_ℂ).re =
        -(⟪w.fst, coupling _ (cutWeight s h c) m.fst⟫_ℂ).re) := by
  constructor
  · intro w hw
    obtain ⟨d, hd, -⟩ := projected_energy s β h c g hloc hn hβ hh hc ⟨w, hw⟩
    exact ⟨d, hd⟩
  · intro w hw m hm hs ho
    let S := retained (ν := expLaw (pairPotential β c g)) s
    let A := coupling (expLaw (pairPotential β c g)) (cutWeight s h c)
    obtain ⟨d, hd, he⟩ := projected_energy s β h c g hloc hn hβ hh hc
      ⟨w + m, (energyGraph β h c g).add_mem hw hm⟩
    have hproj : S.starProjection (w + m).fst = w.fst := by
      rw [WithLp.add_fst, map_add, (Submodule.starProjection_eq_self_iff (K := S)).mpr hs,
        (Submodule.starProjection_apply_eq_zero_iff S).mpr ho, add_zero]
    change WithLp.toLp 2 (S.starProjection (w + m).fst, d) ∈ energyGraph β h c g at hd
    rw [hproj] at hd
    have hd' : d = w.snd := hodge_pair_unique (pair_smooth β c g) _ hd hw
    change (⟪d, (w + m).snd⟫_ℂ).re = ‖d‖ ^ 2 - (⟪(w + m).fst, A (w + m).fst⟫_ℂ).re at he
    have hkill : A w.fst = 0 := coupling_kills_retained s h c w.fst hs
    have ho' : (⟪m.fst, A m.fst⟫_ℂ).re = 0 :=
      orthogonal_inner_coupling s h c m.fst m.fst ho
    have hself : (⟪w.snd, w.snd⟫_ℂ).re = ‖w.snd‖ ^ 2 := by
      rw [← RCLike.re_to_complex]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) w.snd).symm
    simp only [hd', WithLp.add_snd, WithLp.add_fst, map_add, hkill, zero_add,
      inner_add_left, inner_add_right, Complex.add_re, hself, ho', add_zero] at he
    linarith

end SigmaModel.ScreenWaveProof
