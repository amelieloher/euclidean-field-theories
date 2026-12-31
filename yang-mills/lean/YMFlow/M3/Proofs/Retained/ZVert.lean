module

public import YMFlow.M3.Proofs.Retained.VtL
public import YMFlow.M3.Proofs.Retained.RotV

/-!
# x.retained, stage E7: the limit of the vertices on `ℤ⁴`

`phiTr_fine`, `phiTr_mix`: along the limit of the coarse lines `sA^{(1)}` the limits of the vertices are the vertices `phiTr` of `Φ` at
`(Ũ^{(t)}, U^{(t)})`. `VT_tr`: the vertices on the tori converge to `phF`, the vertices `phiTr` without the slots on the tree.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (X : Lie N) (W0 : LocalAction N c Cj)

/-! ## Fine slots -/

theorem labDeriv_fine {d : ℕ} (js : Fin d → FLab N) (t : ℝ) :
    labDeriv (treeF K X W0 t) (fun r => (.inl (js r).1, (js r).2)) = phiD K W0 X (lk js) (bs js) t := by
  unfold phiD dirDeriv labDeriv
  refine congrArg (fun F : (Fin d → ℝ) → ℝ => iteratedFDeriv ℝ d F 0 fun r => Pi.single r 1) (funext fun s => ?_)
  have h1 : jFine (∑ r, s r • Pi.single (.inl (js r).1 : JLink) (lieBasis N (js r).2)) = 0 + ∑ i, s i • atLink (js i).1 (lieBasis N (js i).2) := by
    funext e
    simp only [jFine, zero_add, Finset.sum_apply, Pi.smul_apply, atLink, Pi.single_apply, Sum.inl.injEq]
  have h2 : jCoarse (∑ r, s r • Pi.single (.inl (js r).1 : JLink) (lieBasis N (js r).2)) = 0 := by
    funext e
    simp only [jCoarse, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq, if_false, smul_zero, Finset.sum_const_zero, Pi.zero_apply]
  unfold treeF
  rw [h1, h2]
  have h3 : expMul (0 : Field ℤ (Lie N)) (magField X t) = magField X t := funext fun f => by
    show expSU (0 : Lie N) * _ = _
    rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]
  rw [h3]
  rfl

theorem phiTr_fine (H : HaarChart N) (hX : ‖X‖ = 1) {d : ℕ} (hd0 : 0 < d) (js : Fin d → FLab N) :
    phiTr K X W0 (fun r => (.inl (js r).1, (js r).2)) = T3.mk fun n => phiZ K W0 (uA (magA1 X)) (uA (aT K.b X)) n js := by
  haveI : NeZero d := ⟨hd0.ne'⟩
  unfold phiTr
  simp only [labDeriv_fine]
  exact congrArg T3.mk (funext fun n => (phi_A1 H K W0 hX (Nat.lt_succ_iff.1 n.2) js).symm)

/-! ## A coarse slot -/

/-- The fields on the joint links in the term of `g`. -/
def lamZ (g : Link ℤ) (A : JLink → Lie N) : YL K := (A (.inr g), rB (XB K) (coarseZ K.b g.1) (jFine A))

/-- The base point of the term of `g`. -/
def basZ (g : Link ℤ) : YL K := (magA1 X g, rB (XB K) (coarseZ K.b g.1) (aT K.b X))

/-- A coarse term at `exp(x)`, `exp(A)exp(B)`. -/
theorem term_rhoG (g : Link ℤ) (x : Lie N) (A B : Field ℤ (Lie N)) : rho (expSU x * (coarseQ K (expMul A (expMul B 1)) g)⁻¹) =
    rhoG K g.2 (x, (rB (XB K) (coarseZ K.b g.1) A, rB (XB K) (coarseZ K.b g.1) B)) := by
  unfold rhoG Gc gρ coarseQ
  congr 3
  refine dep_q K g.2 _ _ fun l hl => ?_
  have hl' : l ∈ XB K := hl
  simp only [translate, expMul, extendZero, dif_pos hl', rB, Pi.one_apply]

/-- A term of the action near the base point. -/
theorem term_RG {ρ : ℝ} (O : LgOk N ρ) {g : Link ℤ} {t : ℝ} (ht : ‖t • magA1 X g‖ < ρ) {A : JLink → Lie N} (hA : ‖A (.inr g)‖ < ρ) :
    rho (expMul (jCoarse A) (magField X t) g * (coarseQ K (expMul (jFine A) (magTilde K.b X t)) g)⁻¹) = RG K g.2 (lamZ K g A, t • basZ K X g) := by
  have h1 : expMul (jCoarse A) (magField X t) g = expSU (Lg (A (.inr g), t • magA1 X g)) := by
    rw [O.ex _ _ hA ht, ← YMFlow.Lib.Taylor.magField_eq_expMul X t g]; rfl
  rw [h1, YMFlow.Lib.Taylor.magTilde_eq, term_rhoG]
  rfl

/-- The slice of the labels. -/
def slZ {d : ℕ} (is : Fin d → JLab N) (s : Fin d → ℝ) : JLink → Lie N := ∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2)

theorem slZ_apply {d : ℕ} (is : Fin d → JLab N) (s : Fin d → ℝ) (i : JLink) :
    slZ is s i = ∑ r, s r • (Pi.single (is r).1 (lieBasis N (is r).2) : JLink → Lie N) i := by
  unfold slZ; rw [Finset.sum_apply]; rfl

/-- The slice in the term of `g`. -/
def slL (g : Link ℤ) {d : ℕ} (is : Fin d → JLab N) : (Fin d → ℝ) →L[ℝ] YL K :=
  ∑ r, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) r).smulRight (lamZ K g (Pi.single (is r).1 (lieBasis N (is r).2)))

theorem slL_apply (g : Link ℤ) {d : ℕ} (is : Fin d → JLab N) (s : Fin d → ℝ) : slL K g is s = lamZ K g (slZ is s) := by
  have h : slL K g is s = ∑ r, s r • lamZ K g (Pi.single (is r).1 (lieBasis N (is r).2)) := by simp [slL]
  rw [h]
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [Prod.fst_sum]
    exact (slZ_apply is s _).symm
  · rw [Prod.snd_sum, Finset.sum_apply]
    exact (slZ_apply is s _).symm

theorem slL_single (g : Link ℤ) {d : ℕ} (is : Fin d → JLab N) (r : Fin d) :
    slL K g is (Pi.single r 1) = lamZ K g (Pi.single (is r).1 (lieBasis N (is r).2)) := by
  have h : slL K g is (Pi.single r 1) = ∑ r', (Pi.single r 1 : Fin d → ℝ) r' • lamZ K g (Pi.single (is r').1 (lieBasis N (is r').2)) := by
    simp [slL]
  rw [h, Finset.sum_eq_single r (fun r' _ h' => by simp [h']) (by simp)]; simp

theorem jsingle_off {i j : JLink} (h : i ≠ j) (Y : Lie N) : (Pi.single j Y : JLink → Lie N) i = 0 := Pi.single_eq_of_ne (M := fun _ => Lie N) h Y

/-- The label of a slot in the term of `g`. -/
theorem lamZ_lab {g : Link ℤ} {i : JLab N} (hi : ∀ e α, i = (.inl e, α) → ¬ inTree K.b e) :
    lamZ K g (Pi.single i.1 (lieBasis N i.2)) = labZ K g i := by
  obtain ⟨e | f, α⟩ := i
  · rw [labZ_free g (hi e α rfl) α]
    refine Prod.ext (jsingle_off (j := .inl e) Sum.inr_ne_inl (lieBasis N α)) (funext fun l => ?_)
    show (Pi.single (.inl e : JLink) (lieBasis N α) : JLink → Lie N) (.inl _) = atLink e (lieBasis N α) _
    unfold atLink
    rw [Pi.single_apply, Pi.single_apply]
    simp only [Sum.inl.injEq]
  · refine Prod.ext ?_ (funext fun l => jsingle_off (j := .inr f) Sum.inl_ne_inr (lieBasis N α))
    show (Pi.single (.inr f : JLink) (lieBasis N α) : JLink → Lie N) (.inr _) = atLink f (lieBasis N α) _
    unfold atLink
    rw [Pi.single_apply, Pi.single_apply]
    simp only [Sum.inr.injEq]

/-- The slice of the fine part as a slice on the fine links. -/
theorem slZ_fine {d : ℕ} (is : Fin d → JLab N) (s : Fin d → ℝ) : jFine (slZ is s) =
    (0 : Field ℤ (Lie N)) + ∑ r, s r • atLink (Sum.elim id (fun _ => (0, 0)) (is r).1) (Sum.elim (fun _ => lieBasis N (is r).2) (fun _ => 0) (is r).1) := by
  funext e
  rw [zero_add, Finset.sum_apply]
  refine (slZ_apply is s _).trans (Finset.sum_congr rfl fun r _ => ?_)
  rw [Pi.smul_apply]
  congr 1
  rcases (is r).1 with e' | f
  · show (Pi.single (.inl e' : JLink) (lieBasis N (is r).2) : JLink → Lie N) (.inl e) = atLink e' _ e
    unfold atLink
    rw [Pi.single_apply, Pi.single_apply]
    simp only [Sum.inl.injEq]
    rfl
  · show (Pi.single (.inr f : JLink) (lieBasis N (is r).2) : JLink → Lie N) (.inl e) = atLink _ 0 e
    unfold atLink
    rw [Pi.single_zero, Pi.zero_apply]
    exact Pi.single_eq_of_ne (by simp) _

theorem killC_apply {d : ℕ} (r₀ r : Fin d) (s : Fin d → ℝ) : Lib.Critical.offL r₀ s r = if r = r₀ then 0 else s r := by
  unfold Lib.Critical.offL
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- The fine part does not see a coarse slot. -/
theorem slZ_kill {d : ℕ} {is : Fin d → JLab N} {r₀ : Fin d} {f : Link ℤ} {α : LieIdx N} (hf : is r₀ = (.inr f, α)) (s : Fin d → ℝ) :
    jFine (slZ is (Lib.Critical.offL r₀ s)) = jFine (slZ is s) := funext fun e => by
  refine (slZ_apply is _ _).trans (Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (slZ_apply is s _).symm)
  rw [killC_apply]
  split_ifs with h
  · rw [h, hf, Pi.single_eq_of_ne (by simp), smul_zero, smul_zero]
  · rfl

include K in
/-- The coarse part of the slice is small near zero. -/
theorem slZ_small {ρ : ℝ} (hρ : 0 < ρ) (g : Link ℤ) {d : ℕ} (is : Fin d → JLab N) : ∀ᶠ s : Fin d → ℝ in 𝓝 0, ‖slZ is s (.inr g)‖ < ρ := by
  have h1 := ((ContinuousLinearMap.fst ℝ (Lie N) (XL K)).comp (slL K g is)).continuous.norm.tendsto 0
  refine (h1.eventually (gt_mem_nhds (by rw [map_zero, norm_zero]; exact hρ))).mono fun s hs => ?_
  have h2 : ((ContinuousLinearMap.fst ℝ (Lie N) (XL K)).comp (slL K g is)) s = slZ is s (.inr g) := congrArg Prod.fst (slL_apply K g is s)
  rwa [h2] at hs

/-- **The derivatives of the action with a slot at the coarse link `f`.** -/
theorem labDeriv_mix (H : HaarChart N) {d : ℕ} (is : Fin d → JLab N) (hi : ∀ r e α, is r = (.inl e, α) → ¬ inTree K.b e) (r₀ : Fin d) (f : Link ℤ)
    (α : LieIdx N) (hf : is r₀ = (.inr f, α)) {ρ : ℝ} (O : LgOk N ρ) :
    ∀ᶠ t : ℝ in 𝓝 0, labDeriv (treeF K X W0 t) is = RVe K f.2 (fun r => labZ K f (is r)) (t • basZ K X f) := by
  obtain ⟨δ, hδ, hR⟩ := RG_near H K d
  set Fs : Finset (Link ℤ) := Finset.univ.biUnion fun r => (cpK_fin K (is r).1).toFinset
  have hfs : f ∈ Fs := Finset.mem_biUnion.2 ⟨r₀, Finset.mem_univ _, (cpK_fin K (is r₀).1).mem_toFinset.2 (by
    rw [hf]; exact Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self f))⟩
  have hl : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : E) {x : ℝ}, 0 < x → ∀ᶠ t : ℝ in 𝓝 0, ‖t • y‖ < x := fun y x hx =>
    (tendsto_line y).norm.eventually (gt_mem_nhds (by rwa [norm_zero]))
  have e1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ g : Fs, ‖t • magA1 X g.1‖ < ρ ∧ ‖t • basZ K X g.1‖ < δ := eventually_all.2 fun g => (hl _ O.pos).and (hl _ hδ)
  filter_upwards [e1] with t ht
  set C : ℝ := ∑ g : Fs, rho (magField X t g.1 * (coarseQ K (magTilde K.b X t) g.1)⁻¹)
  set w : (Fin d → ℝ) → ℝ := fun s => W0.diff (magTilde K.b X t) (expMul (jFine (slZ is s)) (magTilde K.b X t)) - C
  have hw : ContDiffAt ℝ d w 0 := by
    refine ContDiffAt.sub ?_ contDiffAt_const
    simp only [slZ_fine]
    exact (diff_slice W0.toLocalTerms _ _ _ d).1
  have hk : ∀ s, w (Lib.Critical.offL r₀ s) = w s := fun s => by simp only [w, slZ_kill hf s]
  have hsm : ∀ᶠ s : Fin d → ℝ in 𝓝 0, ∀ g : Fs, ‖slZ is s (.inr g.1)‖ < ρ := eventually_all.2 fun g => slZ_small K O.pos g.1 is
  have key : (fun s => treeF K X W0 t (slZ is s)) =ᶠ[𝓝 0] fun s => w (Lib.Critical.offL r₀ s) + ∑ g : Fs, RG K g.1.2 (slL K g.1 is s, t • basZ K X g.1) := by
    filter_upwards [hsm] with s hs
    rw [hk]
    unfold treeF jointPhiDiff
    rw [tsum_eq_sum (s := Fs) fun g hg => ?_]
    · rw [← Finset.sum_coe_sort Fs, Finset.sum_sub_distrib]
      have h3 : ∀ g : Fs, rho (expMul (jCoarse (slZ is s)) (magField X t) g.1 * (coarseQ K (expMul (jFine (slZ is s)) (magTilde K.b X t)) g.1)⁻¹) =
          RG K g.1.2 (slL K g.1 is s, t • basZ K X g.1) := fun g => by rw [slL_apply]; exact term_RG K X O (ht g).1 (hs g)
      rw [Finset.sum_congr rfl fun g _ => h3 g]
      simp only [w, C]; ring
    · have h0 : ∀ i ∈ cpK K g, slZ is s i = 0 := fun i hi' => (slZ_apply is s i).trans (Finset.sum_eq_zero fun r _ => by
        rw [Pi.single_eq_of_ne (fun h => hg (Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, (cpK_fin K _).mem_toFinset.2 (by
          show (is r).1 ∈ cpK K g
          rw [← h]; exact hi')⟩)), smul_zero])
      have h4 : expMul (jCoarse (slZ is s)) (magField X t) g = magField X t g := by
        show expSU (slZ is s (.inr g)) * _ = _
        rw [h0 _ (Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self g)), YMFlow.Lib.SUChart.expSU_zero', one_mul]
      have h5 : coarseQ K (expMul (jFine (slZ is s)) (magTilde K.b X t)) g = coarseQ K (magTilde K.b X t) g := coarseQ_congr K fun e he => by
        show expSU (slZ is s (.inl e)) * _ = _
        rw [h0 _ (Finset.inl_mem_disjSum.2 he), YMFlow.Lib.SUChart.expSU_zero', one_mul]
      rw [h4, h5, sub_self]
  have hone := it_one (F := YL K) (Lib.Critical.offL r₀) hw (t := fun (g : Fs) z => RG K g.1.2 (z, t • basZ K X g.1)) (fun g => slL K g.1 is)
    (fun g => ContDiffAt.comp (g := RG K g.1.2) (f := fun z => (z, t • basZ K X g.1)) 0 (hR _ _ (ht g).2) (contDiffAt_id.prodMk contDiffAt_const))
    (fun r => Pi.single r 1) r₀ ⟨f, hfs⟩ (funext fun r => by
      rw [killC_apply]
      split_ifs with h
      · rfl
      · exact Pi.single_eq_of_ne h _) fun g hg => by
      have hg' : g.1 ≠ f := fun h => hg (Subtype.ext h)
      rw [slL_single, hf]
      exact Prod.ext (jsingle_off (j := .inr f) (fun h => hg' (Sum.inr_injective h)) (lieBasis N α)) (funext fun l => jsingle_off (j := .inr f) Sum.inl_ne_inr (lieBasis N α))
  have e2 : labDeriv (treeF K X W0 t) is = iteratedFDeriv ℝ d (fun s => treeF K X W0 t (slZ is s)) 0 fun r => Pi.single r 1 := rfl
  rw [e2, it_congr key]
  refine hone.trans ((RVe_eq K _ (hR _ _ (ht ⟨f, hfs⟩).2) _).trans ?_)
  congr 1
  funext r
  exact (slL_single K f is r).trans (lamZ_lab K fun e α h => hi r e α h)

/-- **The limit with a coarse slot.** -/
theorem phiTr_mix (H : HaarChart N) {ρ : ℝ} (O : LgOk N ρ) {d : ℕ} (is : Fin d → JLab N) (hi : ∀ r e α, is r = (.inl e, α) → ¬ inTree K.b e)
    (r₀ : Fin d) (f : Link ℤ) (α : LieIdx N) (hf : is r₀ = (.inr f, α)) :
    phiTr K X W0 is = mxZ K (uA (magA1 X)) (uA (aT K.b X)) f is := by
  refine (tT_congr (labDeriv_mix K X W0 H is hi r₀ f α hf O)).trans (congrArg T3.mk (funext fun n => ?_))
  refine (chJ_line (RVe_sm H K f.2 _) ?_ ?_ (Nat.lt_succ_iff.1 n.2)).symm
  · unfold pthZ basZ
    rw [pZ_uA, pZ_uA, if_pos rfl, if_pos rfl]
  · unfold pthZ
    rw [pZ_uA, pZ_uA, if_neg (by norm_num), if_neg (by norm_num)]; rfl

/-- The vertices without the slots on the tree. -/
def phF {d : ℕ} (is : Fin d → JLab N) : T3 := if ∃ r e α, is r = (.inl e, α) ∧ inTree K.b e then 0 else phiTr K X W0 is

variable {K X W0} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {ρ : ℝ}

/-- **The vertices on the tori converge to the vertices at `(Ũ^{(t)}, U^{(t)})`.** -/
theorem VT_tr (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (H : HaarChart N) (O : LgOk N ρ) (hX : ‖X‖ = 1)
    (hcc : ∀ m, ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide (Lc m)) (cc m (s • A m)) = gam K UT A m s)
    (hA : ∀ θ, 0 < θ → CLine h.hL θ A fun ℓ => crd (magA1 X) ℓ) (hu : ulim UZ (fun ℓ => crd (magA1 X) ℓ) = uA (aT K.b X))
    {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) : VL (jSys K h.hL) (fun m (is : Fin d → JT K (Lc m)) => VT K W0 (cc m) (A m) is) (phF K X W0) := by
  refine VT_VL h H O hcc hA hd hd0 (fun is r₀ e α hr he => if_pos ⟨r₀, e, α, hr, he⟩) (fun is hi r₀ f α hr => ?_) fun js hj => ?_
  · rw [hu]
    refine (if_neg ?_).trans (phiTr_mix K X W0 H O is hi r₀ f α hr)
    rintro ⟨r, e, α, h1, h2⟩
    exact hi r e α h1 h2
  · rw [hu]
    refine (if_neg ?_).trans (phiTr_fine K X W0 H hX hd0 js)
    rintro ⟨r, e, α, h1, h2⟩
    obtain ⟨h3, -⟩ := Prod.mk.inj h1
    exact hj r (by rw [Sum.inl_injective h3]; exact h2)

end YMFlow.M3.Proofs.Retained
