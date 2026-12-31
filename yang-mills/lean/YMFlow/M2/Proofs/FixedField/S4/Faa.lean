module

public import YMFlow.M2.Proofs.FixedField.S1.Bch
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Taylor.Taylor02

/-!
# l.fixedfield, helper: mixed derivatives in the coordinates `exp(x) exp(y)` (Faà di Bruno)

For directions `dirs k = (x_k, y_k)` (fields vanishing off a finite set `L₀` of links), the mixed derivative
of order `m` at `0` of `σ ↦ F(exp(Σσ_k x_k) exp(Σσ_k y_k))` is a fixed linear combination `Lam` of the
derivatives `D^kF(exp ·)(0)` at the links of `L₀` (`faa`): the function is `G ∘ β` with `β` the linkwise
`bch`, and Mathlib's `iteratedFDeriv_comp` (`taylorComp`) applies.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.SUChart (expSU_zero')
open YMFlow.Lib.Taylor (iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R] {m : ℕ}

/-- `σ ↦ F(exp(Σ σ_k x_k) exp(Σ σ_k y_k))`. -/
def phiD (F : Field R (SU N) → ℝ) (dirs : Fin m → Field R (Lie N) × Field R (Lie N)) (σ : Fin m → ℝ) : ℝ :=
  F (expMul (∑ k, σ k • (dirs k).1) (expMul (∑ k, σ k • (dirs k).2) 1))

/-- The derivative of `bch` along the block `j` of `c`, at the link `l`. -/
def wv (dirs : Fin m → Field R (Lie N) × Field R (Lie N)) (c : OrderedFinpartition m) (j : Fin c.length)
    (l : Link R) : Lie N :=
  iteratedFDeriv ℝ (c.partSize j) (S1.bchL N) 0 (fun r => ((dirs (c.emb j r)).1 l, (dirs (c.emb j r)).2 l))

/-- The linear combination of the jets `J`. -/
def Lam (J : (k : ℕ) → (Fin k → Link R) → (Fin k → Lie N) → ℝ) (L₀ : Finset (Link R))
    (dirs : Fin m → Field R (Lie N) × Field R (Lie N)) : ℝ :=
  ∑ c : OrderedFinpartition m, ∑ ls : Fin c.length → L₀,
    J c.length (fun j => (ls j : Link R)) (fun j => wv dirs c j (ls j))

/-- The jets of `F` in the exponential chart at `1`. -/
def jetF (F : Field R (SU N) → ℝ) (k : ℕ) (ls : Fin k → Link R) (Zs : Fin k → Lie N) : ℝ :=
  dirDeriv (coarseChart F 1) 0 ls Zs

/-- The function of the coordinates on `L₀`. -/
def GLf (F : Field R (SU N) → ℝ) (L₀ : Finset (Link R)) (C : L₀ → Lie N) : ℝ :=
  F (expMul (extendZero L₀ C) 1)

/-- `σ ↦ (Σσ_k x_k, Σσ_k y_k)` on `L₀`. -/
def linD (L₀ : Finset (Link R)) (dirs : Fin m → Field R (Lie N) × Field R (Lie N)) :
    (Fin m → ℝ) →L[ℝ] (L₀ → Lie N) × (L₀ → Lie N) :=
  (∑ k, (ContinuousLinearMap.proj k).smulRight (fun l : L₀ => (dirs k).1 l)).prod
    (∑ k, (ContinuousLinearMap.proj k).smulRight (fun l : L₀ => (dirs k).2 l))

omit [CommRing R] [DecidableEq R] in
theorem linD_apply (L₀ : Finset (Link R)) (dirs : Fin m → Field R (Lie N) × Field R (Lie N))
    (σ : Fin m → ℝ) :
    linD L₀ dirs σ = (fun l : L₀ => ∑ k, σ k • (dirs k).1 l, fun l : L₀ => ∑ k, σ k • (dirs k).2 l) := by
  simp only [linD, ContinuousLinearMap.prod_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  ext l <;> simp

omit [CommRing R] in
theorem phiD_eventually (F : Field R (SU N) → ℝ) (L₀ : Finset (Link R))
    (dirs : Fin m → Field R (Lie N) × Field R (Lie N))
    (hs : ∀ k l, l ∉ L₀ → (dirs k).1 l = 0 ∧ (dirs k).2 l = 0) :
    phiD F dirs =ᶠ[𝓝 0] fun σ => GLf F L₀ (S1.Bch (linD L₀ dirs σ)) := by
  have ht : Tendsto (linD L₀ dirs) (𝓝 0) (𝓝 0) := by
    have := (linD L₀ dirs).continuous.tendsto 0
    rwa [map_zero] at this
  filter_upwards [ht.eventually S1.eventually_expSU_Bch] with σ hσ
  unfold phiD GLf
  congr 1
  funext e
  simp only [expMul, extendZero, Pi.one_apply, mul_one]
  by_cases he : e ∈ L₀
  · rw [dif_pos he, hσ ⟨e, he⟩, linD_apply]
    simp [Finset.sum_apply, Pi.smul_apply]
  · rw [dif_neg he, expSU_zero']
    have h1 : (∑ k, σ k • (dirs k).1) e = 0 := by
      simp [Finset.sum_apply, (hs _ e he).1]
    have h2 : (∑ k, σ k • (dirs k).2) e = 0 := by
      simp [Finset.sum_apply, (hs _ e he).2]
    rw [h1, h2, expSU_zero', one_mul]

omit [CommRing R] [DecidableEq R] in
/-- The components of the derivatives of `β = Bch ∘ linD`. -/
theorem iter_beta (L₀ : Finset (Link R)) (dirs : Fin m → Field R (Lie N) × Field R (Lie N)) (p : ℕ)
    (v : Fin p → Fin m → ℝ) (l : L₀) :
    iteratedFDeriv ℝ p (fun σ => S1.Bch (linD L₀ dirs σ)) 0 v l =
      iteratedFDeriv ℝ p (S1.bchL N) 0 (fun r => ((linD L₀ dirs (v r)).1 l, (linD L₀ dirs (v r)).2 l)) := by
  have hB : ContDiffAt ℝ p (fun σ => S1.Bch (linD L₀ dirs σ)) 0 := by
    have h := S1.contDiffAt_Bch (N := N) (ι := L₀) p
    rw [← map_zero (linD L₀ dirs)] at h
    exact h.comp _ (linD L₀ dirs).contDiff.contDiffAt
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L₀ => Lie N) l).iteratedFDeriv_comp_left hB
    (i := p) le_rfl
  have h2 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L₀ => Lie N) l) ∘
      (fun σ => S1.Bch (linD L₀ dirs σ)) = (S1.bchL N) ∘ ((S1.pairE l).comp (linD L₀ dirs)) := by
    funext σ; rfl
  have hb : ContDiffAt ℝ p (S1.bchL N) (((S1.pairE l).comp (linD L₀ dirs)) 0) := by
    rw [map_zero]; exact S1.contDiffAt_bchL.of_le (WithTop.coe_le_coe.2 le_top)
  have h3 := iteratedFDeriv_comp_clm_at ((S1.pairE l).comp (linD L₀ dirs)) hb (le_refl p)
  rw [h2, h3, map_zero] at h1
  have h4 := congrArg (fun M => M v) h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at h4
  rw [← h4]
  rfl

omit [CommRing R] [DecidableEq R] in
theorem linD_single (L₀ : Finset (Link R)) (dirs : Fin m → Field R (Lie N) × Field R (Lie N)) (k : Fin m)
    (l : L₀) :
    ((linD L₀ dirs (Pi.single k 1)).1 l, (linD L₀ dirs (Pi.single k 1)).2 l) =
      ((dirs k).1 l, (dirs k).2 l) := by
  rw [linD_apply]
  simp [Pi.single_apply]

omit [CommRing R] in
/-- A multilinear map on `L₀ → Lie N` is the sum of its values at single links. -/
theorem multi_expand {k : ℕ} (L₀ : Finset (Link R))
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => (L₀ → Lie N)) ℝ) (W : Fin k → L₀ → Lie N) :
    M W = ∑ ls : Fin k → L₀, M (fun j => Pi.single (ls j) (W j (ls j))) := by
  have hW : W = fun j => ∑ l : L₀, Pi.single l (W j l) := by
    funext j; exact (Finset.univ_sum_single (W j)).symm
  conv_lhs => rw [hW]
  exact M.map_sum _

/-- The jets of `F` are the derivatives of `GLf F L₀` at single links. -/
theorem jetF_eq (F : Field R (SU N) → ℝ) (L₀ : Finset (Link R)) {k : ℕ}
    (hF : ContDiffAt ℝ k (GLf F L₀) 0) (ls : Fin k → L₀) (Zs : Fin k → Lie N) :
    jetF F k (fun j => (ls j : Link R)) Zs =
      iteratedFDeriv ℝ k (GLf F L₀) 0 (fun j => Pi.single (ls j) (Zs j)) := by
  let sl : (Fin k → ℝ) →L[ℝ] (L₀ → Lie N) :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight (Pi.single (ls j) (Zs j) : L₀ → Lie N)
  have hsl : ∀ t, sl t = ∑ j, t j • (Pi.single (ls j) (Zs j) : L₀ → Lie N) := fun t => by
    simp [sl]
  have hfun : (fun t : Fin k → ℝ => coarseChart F 1 (0 + ∑ j, t j • atLink (ls j : Link R) (Zs j))) =
      GLf F L₀ ∘ sl := by
    funext t
    simp only [Function.comp_apply, coarseChart, GLf, zero_add, hsl]
    congr 2
    funext e
    simp only [extendZero, Finset.sum_apply, Pi.smul_apply, atLink]
    by_cases he : e ∈ L₀
    · rw [dif_pos he]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      by_cases h : e = ls j
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (congrArg Subtype.val h'))]
    · rw [dif_neg he]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h : e ≠ ls j := fun h => he (h ▸ (ls j).2)
      rw [Pi.single_eq_of_ne h, smul_zero]
  unfold jetF dirDeriv
  rw [hfun]
  have hF' : ContDiffAt ℝ k (GLf F L₀) (sl 0) := by rw [map_zero]; exact hF
  rw [iteratedFDeriv_comp_clm_at sl hF' le_rfl, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  rw [hsl]
  simp [Pi.single_apply]

/-- **Faà di Bruno in the coordinates `exp(x) exp(y)`.** -/
theorem faa (F : Field R (SU N) → ℝ) (L₀ : Finset (Link R)) (dirs : Fin m → Field R (Lie N) × Field R (Lie N))
    (hs : ∀ k l, l ∉ L₀ → (dirs k).1 l = 0 ∧ (dirs k).2 l = 0) (hF : ContDiffAt ℝ m (GLf F L₀) 0) :
    iteratedFDeriv ℝ m (phiD F dirs) 0 (fun i => Pi.single i 1) = Lam (jetF F) L₀ dirs := by
  rw [(phiD_eventually F L₀ dirs hs).iteratedFDeriv ℝ m |>.eq_of_nhds]
  have hB : ContDiffAt ℝ m (fun σ => S1.Bch (linD L₀ dirs σ)) 0 := by
    have h := S1.contDiffAt_Bch (N := N) (ι := L₀) m
    rw [← map_zero (linD L₀ dirs)] at h
    exact h.comp _ (linD L₀ dirs).contDiff.contDiffAt
  have hB0 : S1.Bch (linD L₀ dirs 0) = 0 := by rw [map_zero]; exact S1.Bch_zero
  have hG : ContDiffAt ℝ m (GLf F L₀) (S1.Bch (linD L₀ dirs 0)) := by rw [hB0]; exact hF
  have hc := iteratedFDeriv_comp (g := GLf F L₀) (f := fun σ => S1.Bch (linD L₀ dirs σ)) hG hB (i := m) le_rfl
  have hfc : (GLf F L₀ ∘ fun σ => S1.Bch (linD L₀ dirs σ)) = fun σ => GLf F L₀ (S1.Bch (linD L₀ dirs σ)) := rfl
  rw [hfc] at hc
  rw [hc, hB0]
  unfold FormalMultilinearSeries.taylorComp Lam
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  have hW : c.applyOrderedFinpartition
      (fun j => ftaylorSeries ℝ (fun σ => S1.Bch (linD L₀ dirs σ)) 0 (c.partSize j))
      (fun i : Fin m => (Pi.single i 1 : Fin m → ℝ)) = fun j (l : L₀) => wv dirs c j (l : Link R) := by
    funext j l
    rw [OrderedFinpartition.applyOrderedFinpartition]
    show iteratedFDeriv ℝ (c.partSize j) (fun σ => S1.Bch (linD L₀ dirs σ)) 0 _ l = _
    rw [iter_beta]
    unfold wv
    congr 1
    funext r
    exact linD_single L₀ dirs _ l
  rw [hW]
  show iteratedFDeriv ℝ c.length (GLf F L₀) 0 _ = _
  rw [multi_expand]
  refine Finset.sum_congr rfl fun ls _ => ?_
  rw [jetF_eq F L₀ (hF.of_le (by exact_mod_cast c.length_le)) ls]

end YMFlow.M2.Proofs.FixedField.S4
