module

public import YMFlow.Lib.Ward.RV4
public import YMFlow.Lib.Ward.RV2

/-!
# x.retained, stage D6: the vertices of `Φ` at `(Ũ^{(t)}, U^{(t)})` and in the transport coordinates

`treeF`: the action `Φ` in the coordinates `exp(A)Ũ^{(t)}`, `exp(B)U^{(t)}` at the critical field `Ũ^{(t)}` of the tree gauge. As
`Ũ^{(t)} = g·U^{(t/b²)}` with `g = 1` at the coarse points, it is `jointPhiDiff` in the transport coordinates after a rotation `rJ` of every
label (`treeF_eq`); so its vertices are those of `jointPhiVert` with rotated slots (`tree_vertex`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (dD SmL sliceX fieldsL atI extK SliceNhd phB)
open YMFlow.Lib.SUChart (Ex matActLin)

namespace YMFlow.M3.Proofs.Retained

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)

/-- The tree gauge of `U^{(t/b²)}`. -/
def gTree (t : ℝ) : Gauge ℤ N := cellTreeGaugeZ K.b (magField X (t / (K.b : ℝ) ^ 2))

/-- The rotation of the labels. -/
def rJ (t : ℝ) : JLink → LieEnd N
  | .inl e => Upsilon (fineX K.b X) t (midpt e) (ptR e.1) * adSUMat (gTree K X t e.1)⁻¹
  | .inr e => Upsilon X t (midpt e) (ptR e.1)

/-- The rotated field. -/
def rot (t : ℝ) (A : JLink → Lie N) : JLink → Lie N := fun i => matActLin (rJ K X t i) (A i)

/-- `Φ` in the transport coordinates. -/
def trF (t : ℝ) (A : JLink → Lie N) : ℝ := jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
  (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))

/-- `Φ` in the coordinates at `(Ũ^{(t)}, U^{(t)})`. -/
def treeF (t : ℝ) (A : JLink → Lie N) : ℝ := jointPhiDiff K W0 (magTilde K.b X t) (magField X t)
  (expMul (jFine A) (magTilde K.b X t)) (expMul (jCoarse A) (magField X t))

theorem magTilde_gTree (t : ℝ) : magTilde K.b X t = gaugeAct (gTree K X t) (magField (fineX K.b X) t) := by
  rw [magField_fine]; rfl

theorem gTree_eq (t : ℝ) (x : Pt ℤ) : gTree K X t x = expSU ((t / (K.b : ℝ) ^ 2 * phB K.b x) • X) :=
  YMFlow.Lib.Taylor.cellTreeGaugeZ_magField _ _ _ _

theorem gTree_coarse (t : ℝ) (y : Pt ℤ) : gTree K X t (coarseZ K.b y) = 1 := by
  rw [gTree_eq]
  have h : phB K.b (coarseZ K.b y) = 0 := by simp [phB, coarseZ]
  rw [h, mul_zero, zero_smul, YMFlow.Lib.SUChart.expSU_zero']

/-- The rotated transport coordinate. -/
theorem trA_rot (t : ℝ) (A : JLink → Lie N) (e : Link ℤ) :
    YMFlow.Lib.Taylor.trA (fineX K.b X) t (jFine (rot K X t A)) e = adSU (gTree K X t e.1)⁻¹ (A (.inl e)) := by
  show matAct (Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) (matAct (Upsilon (fineX K.b X) t (midpt e) (ptR e.1) * adSUMat (gTree K X t e.1)⁻¹)
    (A (.inl e))) = _
  rw [YMFlow.Lib.SUChart.matAct_mul, YMFlow.Lib.Taylor.matAct_Upsilon_cancel', YMFlow.Lib.SUChart.matAct_adSUMat]

theorem fine_rot (t : ℝ) (A : JLink → Lie N) : expMul (jFine A) (magTilde K.b X t) =
    gaugeAct (gTree K X t) (transField (fineX K.b X) t (jFine (rot K X t A))) := by
  funext e
  rw [magTilde_gTree, YMFlow.Lib.Taylor.transField_eq]
  simp only [expMul, gaugeAct]
  rw [trA_rot, YMFlow.Lib.SUChart.expSU_adSU]
  show expSU (A (.inl e)) * _ = _
  group

theorem coarse_rot (t : ℝ) (A : JLink → Lie N) : expMul (jCoarse A) (magField X t) = transField X t (jCoarse (rot K X t A)) := by
  funext e
  show expSU (A (.inr e)) * _ = expSU (matAct (Upsilon X t (ptR e.1) (midpt e)) (matAct (Upsilon X t (midpt e) (ptR e.1)) (A (.inr e)))) * _
  rw [YMFlow.Lib.Taylor.matAct_Upsilon_cancel']

theorem rot_zero (t : ℝ) : rot K X t 0 = 0 := funext fun i => map_zero (matActLin (rJ K X t i))

/-- **The two coordinates.** -/
theorem treeF_eq {t : ℝ} (hfl : absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) {A : JLink → Lie N} (hA : ∀ e, ‖A (.inl e)‖ ≤ K.δ₀ / 8) :
    treeF K X W0 t A = trF K X W0 t (rot K X t A) := by
  have hN := YMFlow.Lib.Misc.K_N_pos K
  have hd := K.δ₀_pos
  have hB : ∀ A : JLink → Lie N, (∀ e, ‖A (.inl e)‖ ≤ K.δ₀ / 8) → ∀ f, FlB K (fineX K.b X) t f (jFine (rot K X t A)) := fun A hA f e _ => by
    rw [trA_rot, YMFlow.Lib.SUChart.expSU_adSU, YMFlow.Lib.Haar.absSU_conj]
    exact (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans (hA e)
  have hQ : ∀ A : JLink → Lie N, (∀ e, ‖A (.inl e)‖ ≤ K.δ₀ / 8) → ∀ f, coarseQ K (expMul (jFine A) (magTilde K.b X t)) f =
      coarseQ K (transField (fineX K.b X) t (jFine (rot K X t A))) f := fun A hA f => by
    rw [fine_rot, coarseQ_gauge K hfl (hB A hA f)]
    simp only [gaugeAct, gTree_coarse, one_mul, inv_one, mul_one]
  have h0 : magTilde K.b X t = expMul (jFine (0 : JLink → Lie N)) (magTilde K.b X t) := funext fun e => by
    show _ = expSU (0 : Lie N) * _
    rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]
  have hz : jFine (0 : JLink → Lie N) = 0 := rfl
  have hQ0 : ∀ f, coarseQ K (magTilde K.b X t) f = coarseQ K (magField (fineX K.b X) t) f := fun f => by
    rw [h0, hQ 0 (fun e => by rw [Pi.zero_apply, norm_zero]; positivity) f, rot_zero, hz, transField_zero]
  unfold treeF trF jointPhiDiff
  congr 1
  · rw [fine_rot]
    nth_rewrite 1 [magTilde_gTree]
    exact YMFlow.Lib.Torus.diff_gauge _ _ _ _
  · refine tsum_congr fun f => ?_
    rw [hQ A hA, hQ0, coarse_rot K X t A]

/-! ## Finitely many labels -/

/-- The smoothness of the action in finitely many coordinates. -/
theorem trF_smooth {τ : ℝ} (hτ : 0 < τ) (hfl : ∀ t, |t| < τ → absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) {t : ℝ} (ht : |t| < τ)
    (Y : Finset JLink) (n : ℕ) : ContDiffAt ℝ n (fun a : Y → Lie N => trF K X W0 t (extK Y a)) 0 := by
  classical
  have hF := frg_cp K X hτ hfl
  have hcd : ∀ i, ContDiff ℝ n fun a : Y → Lie N => extK Y a i := fun i =>
    (contDiff_extK Y i).comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  set Fs : Finset (Link ℤ) := Y.biUnion fun i => (hF.fin i).toFinset
  have e : (fun a : Y → Lie N => trF K X W0 t (extK Y a)) = fun a =>
      W0.toLocalTerms.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine (extK Y a))) + ∑ f ∈ Fs, cpT0 K X f t (extK Y a) := by
    funext a
    unfold trF jointPhiDiff
    refine congrArg _ ((tsum_congr fun f => ?_).trans (tsum_eq_sum (s := Fs) (f := fun f => cpT0 K X f t (extK Y a)) fun f hf => ?_))
    · unfold cpT0 cpT
      rw [show jFine (0 : JLink → Lie N) = 0 from rfl, show jCoarse (0 : JLink → Lie N) = 0 from rfl, transField_zero, transField_zero]
    · refine (hF.dep f t _ 0 fun i hi => ?_).trans (hF.zero f t ht)
      refine dif_neg fun hY => hf (Finset.mem_biUnion.2 ⟨i, hY, (hF.fin i).mem_toFinset.2 hi⟩)
  rw [e]
  refine ContDiffAt.add ?_ (ContDiffAt.sum fun f _ => ?_)
  · let q := Fintype.equivFin (Y × LieIdx N)
    let F : Fin (Fintype.card (Y × LieIdx N)) → Field ℤ (Lie N) := fun r => jFine (atI (q.symm r).1.1 (lieBasis N (q.symm r).2))
    have hS : ∀ r, ∀ e ∉ Y.toLeft, F r e = 0 := fun r e he => Pi.single_eq_of_ne (fun h => he (by
      rw [Finset.mem_toLeft, h]; exact (q.symm r).1.2)) _
    have h1 := diff_smooth W0.toLocalTerms (fineX K.b X) t F hS n
    have h2 : ContDiff ℝ n fun (a : Y → Lie N) (r : Fin (Fintype.card (Y × LieIdx N))) => inner ℝ (lieBasis N (q.symm r).2) (a (q.symm r).1) :=
      contDiff_pi.2 fun r => contDiff_const.inner ℝ (contDiff_apply ℝ (Lie N) (q.symm r).1)
    have e2 : ∀ a : Y → Lie N, jFine (extK Y a) = ∑ r, inner ℝ (lieBasis N (q.symm r).2) (a (q.symm r).1) • F r := fun a => by
      funext e
      rw [Finset.sum_apply, ← q.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, F, Pi.smul_apply, jFine, atI]
      by_cases he : (.inl e : JLink) ∈ Y
      · rw [Finset.sum_eq_single ⟨_, he⟩]
        · simp only [Pi.single_eq_same]
          refine (dif_pos he).trans (((lieBasis N).sum_repr _).symm.trans (Finset.sum_congr rfl fun α _ => ?_))
          rw [OrthonormalBasis.repr_apply_apply]
        · intro y _ hy
          refine Finset.sum_eq_zero fun α _ => ?_
          rw [Pi.single_eq_of_ne (fun h => hy (Subtype.ext h.symm)), smul_zero]
        · simp
      · refine (dif_neg he).trans (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun α _ => ?_).symm
        rw [Pi.single_eq_of_ne (fun h => he (by rw [h]; exact y.2)), smul_zero]
    simp only [e2]
    refine ContDiffAt.comp (g := fun y : Fin (Fintype.card (Y × LieIdx N)) → ℝ => W0.toLocalTerms.diff (magField (fineX K.b X) t)
      (transField (fineX K.b X) t (∑ r, y r • F r))) (0 : Y → Lie N) ?_ h2.contDiffAt
    convert h1 using 1
    funext r; simp
  · have h1 := hF.loc_sm f ht n
    have e1 : (fun a : Y → Lie N => cpT0 K X f t (extK Y a)) = fun a => locF (cpK K f) (cpT0 K X f t) (rsK (cpK K f) (extK Y a)) := by
      funext a
      exact hF.dep f t _ _ fun i hi => by simp [extK, rsK, hi]
    rw [e1]
    have h2 : ContDiff ℝ n fun a : Y → Lie N => rsK (cpK K f) (extK Y a) := contDiff_pi.2 fun i : cpK K f => hcd i.1
    refine ContDiffAt.comp (g := locF (cpK K f) (cpT0 K X f t)) (0 : Y → Lie N) ?_ h2.contDiffAt
    convert h1 using 1
    funext i; simp [rsK, extK]

/-- **The vertices at `(Ũ^{(t)}, U^{(t)})`** at fixed `t`. -/
theorem tree_vertex_t {τ : ℝ} (hτ : 0 < τ) (hfl : ∀ t, |t| < τ → absSU (expSU (t • fineX K.b X)) ≤ K.δ₀ / 2) {t : ℝ} (ht : |t| < τ)
    {m : ℕ} (is : Fin m → JLab N) : labDeriv (treeF K X W0 t) is =
      ∑ β : Fin m → LieIdx N, (∏ r, rJ K X t (is r).1 (β r) (is r).2) * labDeriv (trF K X W0 t) fun r => ((is r).1, β r) := by
  classical
  set Y : Finset JLink := Finset.univ.image fun r => (is r).1
  set cut : (JLink → Lie N) → JLink → Lie N := fun A => extK Y (rsK Y A)
  have hcut : ∀ A : JLink → Lie N, (∀ e, e ∉ Y → A e = 0) → cut A = A := fun A hA => funext fun i => by
    by_cases h : i ∈ Y
    · simp [cut, extK, rsK, h]
    · simp [cut, extK, h, hA i h]
  have hsup : ∀ (G : (JLink → Lie N) → ℝ) (β : Fin m → LieIdx N), dD G 0 (List.ofFn fun r => ((is r).1, lieBasis N (β r))) =
      dD (fun A => G (cut A)) 0 (List.ofFn fun r => ((is r).1, lieBasis N (β r))) := fun G β =>
    dD_congr_supp _ fun A hA => by
      rw [hcut A fun e he => hA e fun h => he ?_]
      rw [List.map_ofFn] at h
      obtain ⟨r, hr⟩ := List.mem_ofFn.1 h
      exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩
  have hS := YMFlow.Lib.Taylor.sliceNhd_small (N := N) Y (δ := K.δ₀ / 8) (by have := K.δ₀_pos; positivity)
  have key := loc_cov (K := Y) (F := fun A => trF K X W0 t (cut A)) (fun A A' h => by
      refine congrArg (fun B => trF K X W0 t (extK Y B)) (funext fun i => h i.1 i.2))
    (fun n => by
      have h := trF_smooth K X W0 hτ hfl ht Y n
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
      refine congrArg (fun B => trF K X W0 t (extK Y B)) (funext fun i => ?_)
      simp [rsK, extK])
    (F' := fun A => treeF K X W0 t (cut A)) (M := rJ K X t) (σ := id) Function.injective_id hS (fun A hA => by
      have h1 : ∀ e, ‖cut A (.inl e)‖ ≤ K.δ₀ / 8 := fun e => by
        by_cases h : (.inl e : JLink) ∈ Y
        · simpa [cut, extK, rsK, h] using (hA _ h).le
        · have := K.δ₀_pos
          simp only [cut, extK, h, dif_neg, not_false_eq_true, norm_zero]; positivity
      rw [treeF_eq K X W0 (hfl t ht) h1]
      congr 1
      funext i
      by_cases h : i ∈ Y
      · simp [rot, cut, extK, rsK, h]
      · simp [rot, cut, extK, h]) (fun r => (is r).1) fun r => (is r).2
  rw [← YMFlow.Lib.Taylor.dD_ofFn_labDeriv, hsup]
  refine key.trans (Finset.sum_congr rfl fun β _ => ?_)
  rw [← hsup, ← YMFlow.Lib.Taylor.dD_ofFn_labDeriv]

theorem rJ_smooth (i : JLink) (α β : LieIdx N) : ContDiff ℝ 2 fun t => rJ K X t i α β := by
  cases i with
  | inl e =>
    have h : (fun t => rJ K X t (.inl e)) = fun t => Upsilon (fineX K.b X) t (midpt e) (ptR e.1) *
        YMFlow.Lib.SUChart.ex (adMat X) (-(phB K.b e.1 / (K.b : ℝ) ^ 2) * t) := by
      funext t
      show _ * adSUMat (gTree K X t e.1)⁻¹ = _
      rw [gTree_eq, ← YMFlow.Lib.SUChart.expSU_neg, ← neg_smul, YMFlow.Lib.SUChart.adSUMat_expSU_Scaling]
      congr 2; ring
    have q := ((YMFlow.Lib.Taylor.smM_Upsilon (fineX K.b X) (midpt e) (ptR e.1)).mul
      (YMFlow.Lib.Taylor.smM_ex (adMat X) (-(phB K.b e.1 / (K.b : ℝ) ^ 2)))) α β
    rw [← h] at q
    exact q
  | inr e => exact YMFlow.Lib.Taylor.smM_Upsilon X (midpt e) (ptR e.1) α β

/-- **The vertices at `(Ũ^{(t)}, U^{(t)})`** as elements of `T3`. -/
theorem tree_vertex {m : ℕ} (is : Fin (m + 1) → JLab N) : tT (fun t => labDeriv (treeF K X W0 t) is) =
    ∑ β : Fin (m + 1) → LieIdx N, (∏ r, tT fun t => rJ K X t (is r).1 (β r) (is r).2) * T3.mk (jointPhiVert K W0 X fun r => ((is r).1, β r)) := by
  obtain ⟨τ, hτ, hfl⟩ := exists_fl K X
  have hF := frg_cp K X hτ hfl
  have hv : ∀ is : Fin (m + 1) → JLab N, ContDiffAt ℝ 2 (fun t => labDeriv (trF K X W0 t) is) 0 := fun is => by
    have c2 : ContDiffAt ℝ 2 (PhG (cpT0 K X) (List.ofFn is)) 0 := by rw [List.ofFn_succ]; exact hF.cd _ _
    exact ((emb_cd W0.toLocalTerms (fineX K.b X) is).add c2).congr_of_eventuallyEq
      (hF.ev_lt.mono fun t ht => phi_joint_fl K X W0 hτ hfl ht is)
  have hp : ∀ β : Fin (m + 1) → LieIdx N, ContDiff ℝ 2 fun t => ∏ r, rJ K X t (is r).1 (β r) (is r).2 := fun β =>
    contDiff_prod fun r _ => rJ_smooth K X _ _ _
  rw [tT_congr (hF.ev_lt.mono fun t ht => tree_vertex_t K X W0 hτ hfl ht is), tT_sum _ _ fun β => (hp β).contDiffAt.mul (hv _)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [tT_mul (hp β).contDiffAt (hv _), tT_prod _ fun r => rJ_smooth K X _ _ _]
  rfl

end YMFlow.M3.Proofs.Retained
