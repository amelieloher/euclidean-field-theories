module

public import YMFlow.M3.Proofs.Retained.MixV
public import YMFlow.M3.Proofs.Retained.VertL
public import YMFlow.M3.Proofs.Retained.JSys

/-!
# x.retained, stage E4: the vertices with a coarse slot on a torus, along a coarse line

`VT`: the vertices of `Φ` along a coarse line `s ↦ sA` with the fine base point `cc(sA)`, on the joint labels, as elements of `ℝ[s]/(s³)`.
With a coarse slot at `f` the vertex is the composition of the smooth function `RVe` with the path of the base point in the term of `f` (`VT_mix`),
and it vanishes unless all labels are near `f` (`lab_near`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open YMFlow.Lib.OneStep (piX)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- One constant for the functions `RVe`. -/
theorem RVe_bd (H : HaarChart N) (K : Construction N ε) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Dir) (β : Fin d → YL K) (j : ℕ), j ≤ 2 →
    ‖iteratedFDeriv ℝ j (RVe K i β) 0‖ ≤ C * ∏ r, ‖β r‖ := by
  set T : Dir → YL K → ContinuousMultilinearMap ℝ (fun _ : Fin d => YL K × YL K) ℝ := fun i y =>
    iteratedFDeriv ℝ d (RG K i) (ContinuousLinearMap.inr ℝ (YL K) (YL K) y)
  have hT : ∀ i, ContDiffAt ℝ (2 : ℕ) (T i) 0 := fun i => by
    have h1 : ContDiffAt ℝ (2 : ℕ) (iteratedFDeriv ℝ d (RG K i)) (ContinuousLinearMap.inr ℝ (YL K) (YL K) 0) := by
      rw [map_zero]
      exact (RG_sm H K i (2 + d)).iteratedFDeriv_right (by push_cast; exact le_rfl)
    exact h1.comp 0 (ContinuousLinearMap.inr ℝ (YL K) (YL K)).contDiff.contDiffAt
  refine ⟨∑ i, ∑ j : Fin 3, ‖iteratedFDeriv ℝ (j : ℕ) (T i) 0‖, by positivity, fun i β j hj => ?_⟩
  have h2 := (eval_jet ((hT i).of_le (by exact_mod_cast hj) : ContDiffAt ℝ j (T i) 0) fun r => ((β r, 0) : YL K × YL K)).2
  have hβ : ∀ r, ‖((β r, 0) : YL K × YL K)‖ = ‖β r‖ := fun r => by
    rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
  simp only [hβ] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  refine (Finset.single_le_sum (f := fun j : Fin 3 => ‖iteratedFDeriv ℝ (j : ℕ) (T i) 0‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (⟨j, by omega⟩ : Fin 3))).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j : Fin 3, ‖iteratedFDeriv ℝ (j : ℕ) (T i) 0‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-! ## The labels in a coarse term -/

section Lab

variable {K : Construction N ε} {Lc : ℕ+}

theorem ext_single {b : ℕ} {L : ℕ+} {e : Link (Torus L)} (he : ¬ inTreeT b e) (α : LieIdx N) :
    extL b L (EuclideanSpace.single (⟨e, he⟩, α) 1) = atLink e (lieBasis N α) := by
  have h := extL_toE (N := N) (b := b) (atLink e (lieBasis N α)) fun e' he' => Pi.single_eq_of_ne (fun h => he (by rw [← h]; exact he')) _
  rw [← h]
  congr 1
  ext q
  show _ = inner ℝ (lieBasis N q.2) (atLink e (lieBasis N α) q.1.1)
  by_cases hq : q.1.1 = e
  · have e1 : q.1 = ⟨e, he⟩ := Subtype.ext hq
    rw [hq, atLink, Pi.single_eq_same, orthonormal_iff_ite.1 (lieBasis N).orthonormal]
    by_cases h2 : q.2 = α
    · have : q = (⟨e, he⟩, α) := Prod.ext e1 h2
      rw [this]; simp
    · have : q ≠ (⟨e, he⟩, α) := fun h => h2 (by rw [h])
      simp [this, h2]
  · have : q ≠ (⟨e, he⟩, α) := fun h => hq (by rw [h])
    rw [atLink, Pi.single_eq_of_ne hq, inner_zero_right]; simp [this]

/-- A label in the term of `f`. -/
def lab (K : Construction N ε) (Lc : ℕ+) (f : Link (Torus Lc)) (j : JT K Lc) : YL K := Lam K Lc f (eJ K Lc j)

theorem lab_tree {f : Link (Torus Lc)} {e : Link (Torus (K.fineSide Lc))} (he : inTreeT K.b e) (α : LieIdx N) : lab K Lc f (.inl e, α) = 0 := by
  have h : eJ K Lc (.inl e, α) = 0 := Prod.ext (dif_pos he) rfl
  unfold lab; rw [h, map_zero]

theorem lab_fine (f : Link (Torus Lc)) {e : Link (Torus (K.fineSide Lc))} (he : ¬ inTreeT K.b e) (α : LieIdx N) : lab K Lc f (.inl e, α) =
    (0, piX (coarsePt (fcp K Lc) f.1) (XB K) (atLink e (lieBasis N α))) := by
  have h : eJ K Lc (.inl e, α) = (EuclideanSpace.single (⟨e, he⟩, α) 1, 0) := Prod.ext (dif_neg he) rfl
  unfold lab; rw [h]
  exact Prod.ext rfl (congrArg (piX (coarsePt (fcp K Lc) f.1) (XB K)) (ext_single he α))

theorem lab_coarse (f g : Link (Torus Lc)) (α : LieIdx N) : lab K Lc f (.inr g, α) = (atLink g (lieBasis N α) f, 0) := by
  refine Prod.ext rfl ?_
  show piX _ _ (extL _ _ 0) = 0
  rw [map_zero, map_zero]

theorem norm_lab (f : Link (Torus Lc)) (j : JT K Lc) : ‖lab K Lc f j‖ ≤ 1 := by
  obtain ⟨e | g, α⟩ := j
  · by_cases he : inTreeT K.b e
    · rw [lab_tree he, norm_zero]; exact zero_le_one
    · rw [lab_fine f he, Prod.norm_def, norm_zero]
      have h := norm_bT_le (coarsePt (fcp K Lc) f.1) (XB K) (fun _ : Fin 1 => e) (fun _ => lieBasis N α) 0
      rw [(lieBasis N).orthonormal.1] at h
      exact max_le zero_le_one ((le_max_left _ _).trans h)
  · rw [lab_coarse, Prod.norm_def, norm_zero]
    refine max_le ?_ zero_le_one
    unfold atLink
    by_cases h : f = g
    · rw [h, Pi.single_eq_same, (lieBasis N).orthonormal.1]
    · rw [Pi.single_eq_of_ne h, norm_zero]; exact zero_le_one

/-- The position of a label of a torus. -/
def jposT (K : Construction N ε) (Lc : ℕ+) : JT K Lc → Pt (Torus (K.fineSide Lc))
  | (.inl e, _) => e.1
  | (.inr g, _) => coarsePt (fcp K Lc) g.1

/-- **The labels in the term of `f` are near `f`.** -/
theorem lab_near {f : Link (Torus Lc)} {j : JT K Lc} (h : lab K Lc f j ≠ 0) : pdist (coarsePt (fcp K Lc) f.1) (jposT K Lc j) ≤
    dOrigin (XB K) := by
  obtain ⟨e | g, α⟩ := j
  · have he : ¬ inTreeT K.b e := fun he => h (lab_tree he α)
    by_contra hd
    refine h ?_
    rw [lab_fine f he]
    have h1 := bT_eq_zero (coarsePt (fcp K Lc) f.1) (XB K) (fun _ : Fin 1 => e) (fun _ => lieBasis N α) 0 fun l hl hq => hd (by
      have h2 := pdist_tau_center l.1 (coarsePt (fcp K Lc) f.1)
      have h3 : proj (K.fineSide Lc) (l.1 + liftPt (coarsePt (fcp K Lc) f.1)) = e.1 := congrArg Prod.fst hq
      rw [h3] at h2
      exact h2.trans (YMFlow.Lib.Taylor.pdist_le_dOrigin hl))
    exact Prod.ext rfl (congrArg Prod.fst h1)
  · have hg : f = g := by
      by_contra hg
      exact h ((lab_coarse f g α).trans (Prod.ext (Pi.single_eq_of_ne hg _) rfl))
    subst hg
    exact (le_of_eq (YMFlow.Lib.Poly.pdist_self' (coarsePt (fcp K Lc) f.1))).trans (Nat.zero_le _)

end Lab

/-! ## The vertices along a line -/

theorem sm_two {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Λ : E →L[ℝ] G) (Λ' : F →L[ℝ] G) {γ : ℝ → E} {η : ℝ → F} (hγ : ContDiffAt ℝ 2 γ 0) (hη : ContDiffAt ℝ 2 η 0) :
    ContDiffAt ℝ 2 (fun s => Λ (γ s) + Λ' (η s)) 0 :=
  (Λ.contDiff.contDiffAt.comp 0 hγ).add (Λ'.contDiff.contDiffAt.comp 0 hη)

section VTs

variable {K : Construction N ε} {Lc : ℕ+}

/-- The vertices of `Φ` along the line `s ↦ sA`. -/
def VT (K : Construction N ε) (W0 : LocalAction N c Cj) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (A : Field (Torus Lc) (Lie N)) {d : ℕ} (is : Fin d → JT K Lc) : T3 :=
  tT fun s => iteratedFDeriv ℝ d (Phs K W0 (cc (s • A)) (s • A)) 0 fun r => eJ K Lc (is r)

/-- The path of the base point in the term of `f`. -/
def pth (K : Construction N ε) (A : Field (Torus Lc) (Lie N)) (g : ℝ → Field (Torus (K.fineSide Lc)) (Lie N)) (f : Link (Torus Lc)) (s : ℝ) : YL K :=
  ((ContinuousLinearMap.inl ℝ (Lie N) (XL K)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus Lc) => Lie N) f)) (s • A) +
    ((ContinuousLinearMap.inr ℝ (Lie N) (XL K)).comp (piX (coarsePt (fcp K Lc) f.1) (XB K))) (g s)

variable {W0 : LocalAction N c Cj} {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {A : Field (Torus Lc) (Lie N)} {g : ℝ → Field (Torus (K.fineSide Lc)) (Lie N)} {ρ : ℝ}

theorem pth_sm (hg : ContDiffAt ℝ 2 g 0) (f : Link (Torus Lc)) : ContDiffAt ℝ 2 (pth K A g f) 0 :=
  sm_two _ _ (line_smooth A) hg

theorem pth_zero (h0 : g 0 = 0) (f : Link (Torus Lc)) : pth K A g f 0 = 0 := by
  unfold pth; rw [h0, zero_smul, map_zero, map_zero, add_zero]

theorem pth_jet (hg : ContDiffAt ℝ 2 g 0) (f : Link (Torus Lc)) {j : ℕ} (hj : j ≤ 2) : jetV (pth K A g f) j =
    (jetV (fun s : ℝ => s • A) j f, piX (coarsePt (fcp K Lc) f.1) (XB K) (jetV g j)) := by
  refine (jetV_map (line_smooth A) hg ((ContinuousLinearMap.inl ℝ (Lie N) (XL K)).comp (ContinuousLinearMap.proj f))
    ((ContinuousLinearMap.inr ℝ (Lie N) (XL K)).comp (piX _ (XB K))) hj).trans ?_
  exact Prod.ext (add_zero _) (zero_add _)

theorem bas_pth {s : ℝ} (hs : extL K.b (K.fineSide Lc) (cc (s • A)) = g s) (f : Link (Torus Lc)) :
    bas K Lc (cc (s • A)) (s • A) f = pth K A g f s := by
  refine Prod.ext ?_ ?_
  · show (s • A) f = (s • A) f + 0
    rw [add_zero]
  · show piX _ _ (extL _ _ (cc (s • A))) = 0 + piX _ _ (g s)
    rw [zero_add, hs]

/-- The conditions on the base point near `s = 0`. -/
theorem base_ev (H : HaarChart N) (O : LgOk N ρ) (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = 0)
    (hc : ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide Lc) (cc (s • A)) = g s) (d : ℕ) : ∀ᶠ s : ℝ in 𝓝 0,
      (∀ e, ‖extL K.b (K.fineSide Lc) (cc (s • A)) e‖ < ρ) ∧ (∀ f, ‖(s • A) f‖ < ρ) ∧
      (∀ f : Link (Torus Lc), ContDiffAt ℝ d (RG K f.2) (0, bas K Lc (cc (s • A)) (s • A) f)) ∧
      ∀ f, bas K Lc (cc (s • A)) (s • A) f = pth K A g f s := by
  obtain ⟨δ, hδ, hR⟩ := RG_near H K d
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, ‖g s‖ < ρ := hg.continuousAt.norm.eventually (gt_mem_nhds (by
    show ‖g 0‖ < ρ
    rw [h0, norm_zero]; exact O.pos))
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, ‖s • A‖ < ρ := (line_smooth A).continuousAt.norm.eventually (gt_mem_nhds (by
    show ‖(0 : ℝ) • A‖ < ρ
    rw [zero_smul, norm_zero]; exact O.pos))
  have h3 : ∀ᶠ s : ℝ in 𝓝 0, ∀ f, ‖pth K A g f s‖ < δ := eventually_all.2 fun f =>
    (pth_sm hg f).continuousAt.norm.eventually (gt_mem_nhds (by
      show ‖pth K A g f 0‖ < δ
      rw [pth_zero h0, norm_zero]; exact hδ))
  filter_upwards [h1, h2, h3, hc] with s h1 h2 h3 hc
  refine ⟨fun e => ?_, fun f => (norm_le_pi_norm _ f).trans_lt h2, fun f => ?_, fun f => bas_pth hc f⟩
  · rw [hc]; exact (norm_le_pi_norm _ e).trans_lt h1
  · rw [bas_pth hc f]; exact hR _ _ (h3 f)

/-- **A vertex with a coarse slot.** -/
theorem VT_mix (H : HaarChart N) (O : LgOk N ρ) (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = 0)
    (hc : ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide Lc) (cc (s • A)) = g s) {d : ℕ} (hd : d ≤ 7) (is : Fin d → JT K Lc) (r₀ : Fin d)
    (f : Link (Torus Lc)) (α : LieIdx N) (hf : is r₀ = (.inr f, α)) : VT K W0 cc A is =
      T3.mk fun n => chJ (RVe K f.2 fun r => lab K Lc f (is r)) (jetV (pth K A g f)) n := by
  have e : VT K W0 cc A is = tT fun s => RVe K f.2 (fun r => lab K Lc f (is r)) (pth K A g f s) := by
    refine tT_congr ?_
    filter_upwards [base_ev H O hg h0 hc d] with s hs
    rw [phs_mix hd H O hs.1 hs.2.1 hs.2.2.1 _ r₀ f (lieBasis N α) (by rw [hf]; rfl), hs.2.2.2 f]
    rfl
  rw [e]
  refine congrArg T3.mk (funext fun n => ?_)
  exact tc_chJ (RVe_sm H K f.2 _) (pth_sm hg f) (pth_zero h0 f) (Nat.lt_succ_iff.1 n.2)

/-- A vertex with a slot on the tree vanishes. -/
theorem VT_tree {d : ℕ} (is : Fin d → JT K Lc) (r₀ : Fin d) (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (he : inTreeT K.b e)
    (hf : is r₀ = (.inl e, α)) : VT K W0 cc A is = 0 := by
  have h : eJ K Lc (is r₀) = 0 := by rw [hf]; exact Prod.ext (dif_pos he) rfl
  refine (tT_congr (g := fun _ => 0) (Eventually.of_forall fun s => ?_)).trans tT_zero
  exact ContinuousMultilinearMap.map_coord_zero _ r₀ h

end VTs

end YMFlow.M3.Proofs.Retained
