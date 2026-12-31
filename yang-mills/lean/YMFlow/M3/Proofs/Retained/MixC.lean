module

public import YMFlow.M3.Proofs.Retained.MixB

/-!
# x.retained, stage E5: the vertices with a coarse slot along a sequence of tori

`mix_bd`: they grow more slowly than every exponential and vanish unless all labels are close to each other. `mix_lim`: they converge at every
tuple of labels; the limit `mxZ` is the composition of `RVe` with the limit of the paths of the base points.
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

theorem n3_mk_le {v : Fin 3 → ℝ} {B : ℝ} (h : ∀ n, |v n| ≤ B) : n3 (T3.mk v) ≤ 3 * B := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  show |v 0| + |v 1| + |v 2| ≤ 3 * B
  linarith

theorem tends_mk {F : ℕ → ℕ → ℝ} {G : ℕ → ℝ} (h : ∀ n ≤ 2, Tendsto (fun m => F m n) atTop (𝓝 (G n))) :
    Tendsto (fun m => T3.mk fun n => F m n) atTop (𝓝 (T3.mk fun n => G n)) :=
  (tendsto_pi_nhds (f := fun m => (T3.mk fun n => F m n : T3)) (g := (T3.mk fun n => G n : T3))).2 fun n => h n (Nat.lt_succ_iff.1 n.2)

/-- The arithmetic of the bound. -/
theorem mix_arith {C0 Q M t θ x o p q D : ℝ} (hC0 : 0 ≤ C0) (hQ1 : Q ≤ 1) (hM : 0 ≤ M) (ht : 0 ≤ t) (hx : 0 ≤ x) (ho : 0 ≤ o) (hθ : 2 * t ≤ θ)
    (hxp : x ≤ p) (hq : q ≤ D) : 3 * (2 * (C0 * Q) * (1 + M * Real.exp (t * (x + o))) ^ 2) ≤
      6 * C0 * (1 + M) ^ 2 * Real.exp (θ * o + D) * Real.exp (θ * p - 1 * q) := by
  have hxo : 0 ≤ t * (x + o) := by positivity
  have h1 : 1 ≤ Real.exp (t * (x + o)) := Real.one_le_exp hxo
  have h2 : (1 + M * Real.exp (t * (x + o))) ^ 2 ≤ (1 + M) ^ 2 * Real.exp (2 * t * (x + o)) := by
    have h3 : 1 + M * Real.exp (t * (x + o)) ≤ (1 + M) * Real.exp (t * (x + o)) := by nlinarith
    have h4 : Real.exp (2 * t * (x + o)) = Real.exp (t * (x + o)) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [h4, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 2
  have h5 : Real.exp (2 * t * (x + o)) ≤ Real.exp (θ * o + D) * Real.exp (θ * p - 1 * q) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hθ0 : 0 ≤ θ := by linarith
    have a1 := mul_le_mul_of_nonneg_right hθ (add_nonneg hx ho)
    have a2 := mul_le_mul_of_nonneg_left hxp hθ0
    linarith
  have h6 : C0 * Q ≤ C0 := mul_le_of_le_one_right hC0 hQ1
  calc _ ≤ 3 * (2 * C0 * ((1 + M) ^ 2 * (Real.exp (θ * o + D) * Real.exp (θ * p - 1 * q)))) := by
        gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ = _ := by ring

theorem jSys_posT {K : Construction N ε} {Lc : ℕ → ℕ+} (hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) (m : ℕ) (j : JT K (Lc m)) :
    (jSys K hL).posT m j = jposT K (Lc m) j := by obtain ⟨_ | _, _⟩ := j <;> rfl

theorem exists_rate {c₁ : ℕ → ℝ} (h : ∀ n, 0 < c₁ n) : ∃ a : ℝ, 0 < a ∧ ∀ n ≤ 2, 2 * a ≤ c₁ n := by
  refine ⟨min (c₁ 0) (min (c₁ 1) (c₁ 2)) / 2, by have := lt_min (h 0) (lt_min (h 1) (h 2)); positivity, fun n hn => ?_⟩
  have e : 2 * (min (c₁ 0) (min (c₁ 1) (c₁ 2)) / 2) = min (c₁ 0) (min (c₁ 1) (c₁ 2)) := by ring
  rw [e]
  interval_cases n
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ} {ρ : ℝ}

/-- The path of the base point in the term of `f` on the torus `m`. -/
abbrev pthm (K : Construction N ε) (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N))
    (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m : ℕ) (f : Link (Torus (Lc m))) : ℝ → YL K := pth K (A m) (gam K UT A m) f

variable (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (hA : ∀ θ, 0 < θ → CLine h.hL θ A u)

include hA

/-- The bound of the paths. -/
theorem pth_bd {t : ℝ} (ht : 0 < t) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ m in atTop, ∀ (f : Link (Torus (Lc m))) (j : ℕ), j ≤ 2 → 1 ≤ j →
    ‖jetV (pthm K UT A m f) j‖ ≤ M * Real.exp (t * ((pdist (coarsePt (fcp K (Lc m)) f.1) 0 : ℝ) + dOrigin (XB K))) := by
  obtain ⟨a, ha, hac⟩ := exists_rate h.c10
  set θ := min (t / 4) (a / 2)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθt : 4 * θ ≤ t := by have := min_le_left (t / 4) (a / 2); linarith
  have hθa : 2 * θ ≤ a := by have := min_le_right (t / 4) (a / 2); linarith
  obtain ⟨D, hD, hb⟩ := (hA θ hθ).UDec
  obtain ⟨E, hE, hg⟩ := h.gam_UDec (hA θ hθ) hθ hθa hac
  refine ⟨Fintype.card (LieIdx N) * (D + E), by positivity, (hb.and hg).mono fun m hm f j hj hj' => ?_⟩
  set x := coarsePt (fcp K (Lc m)) f.1
  have hx0 : (0 : ℝ) ≤ (pdist x 0 : ℝ) + dOrigin (XB K) := by positivity
  have hfx : (pdist f.1 0 : ℝ) ≤ pdist x 0 := by
    have h1 : pdist x 0 = K.b * pdist f.1 0 := pdist_coarsePt (fcp K (Lc m)) f.1
    rw [h1]
    exact_mod_cast Nat.le_mul_of_pos_left _ (Lib.Misc.K_b_pos K)
  have b1 : ‖jetV (fun s : ℝ => s • A m) j f‖ ≤ Fintype.card (LieIdx N) * (D * Real.exp (t * ((pdist x 0 : ℝ) + dOrigin (XB K)))) := by
    refine norm_le_crd _ fun α => ?_
    rw [crd_jetV (line_smooth (A m)) hj hj' (f, α)]
    refine (hm.1 j hj (f, α)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD)
    show 1 * θ * (pdist f.1 0 : ℝ) ≤ _
    have h2 : (0 : ℝ) ≤ dOrigin (XB K) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ pdist f.1 0 := Nat.cast_nonneg _
    exact mul_le_mul (by linarith) (by linarith) h3 ht.le
  have b2 := norm_piX_jet (h.gam_smooth A m) hE ht.le (fun n hn ℓ => (hm.2 n hn ℓ).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hθt ((fSys N h.hLf).nT_nonneg m ℓ))) hE)) x (XB K) hj hj'
  have p1 : 0 ≤ Fintype.card (LieIdx N) * D * Real.exp (t * ((pdist x 0 : ℝ) + dOrigin (XB K))) := by positivity
  have p2 : 0 ≤ Fintype.card (LieIdx N) * E * Real.exp (t * ((pdist x 0 : ℝ) + dOrigin (XB K))) := by positivity
  rw [pthm, pth_jet (h.gam_smooth A m) f hj, Prod.norm_def]
  have e : (Fintype.card (LieIdx N) : ℝ) * (D + E) * Real.exp (t * ((pdist x 0 : ℝ) + dOrigin (XB K))) =
      Fintype.card (LieIdx N) * D * Real.exp (t * ((pdist x 0 : ℝ) + dOrigin (XB K))) +
        Fintype.card (LieIdx N) * E * Real.exp (t * ((pdist x 0 : ℝ) + dOrigin (XB K))) := by ring
  rw [e]
  exact max_le (b1.trans (by rw [← mul_assoc]; exact le_add_of_nonneg_right p2)) (b2.trans (le_add_of_nonneg_left p1))

variable (H : HaarChart N) (O : LgOk N ρ) (hcc : ∀ m, ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide (Lc m)) (cc m (s • A m)) = gam K UT A m s)

include H O hcc

/-- **The bound of the vertices with a coarse slot.** -/
theorem mix_bd {d : ℕ} (hd : d ≤ 7) {θ : ℝ} (hθ : 0 < θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ (is : Fin d → JT K (Lc m)) (r₀ : Fin d)
    (f : Link (Torus (Lc m))) (α : LieIdx N), is r₀ = (.inr f, α) →
      n3 (VT K W0 (cc m) (A m) is) ≤ C * Real.exp (θ * npS (jSys K h.hL) m is - 1 * ndS (jSys K h.hL) m is) := by
  obtain ⟨C0, hC0, hR⟩ := RVe_bd H K d
  obtain ⟨M, hM, hp⟩ := pth_bd h hA (t := θ / 2) (by positivity)
  refine ⟨6 * C0 * (1 + M) ^ 2 * Real.exp (θ * dOrigin (XB K) + d * (d * (2 * dOrigin (XB K) : ℝ))), by positivity, hp.mono fun m hm is r₀ f α hf => ?_⟩
  set β : Fin d → YL K := fun r => lab K (Lc m) f (is r)
  set x := coarsePt (fcp K (Lc m)) f.1
  have hx0 : (0 : ℝ) ≤ (pdist x 0 : ℝ) := Nat.cast_nonneg _
  have ho0 : (0 : ℝ) ≤ dOrigin (XB K) := Nat.cast_nonneg _
  rw [VT_mix H O (h.gam_smooth A m) (h.gam_zero H A m) (hcc m) hd is r₀ f α hf]
  have hQ : 0 ≤ ∏ r, ‖β r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have b : ∀ n : Fin 3, |chJ (RVe K f.2 β) (jetV (pthm K UT A m f)) n| ≤
      2 * (C0 * ∏ r, ‖β r‖) * (1 + M * Real.exp (θ / 2 * ((pdist x 0 : ℝ) + dOrigin (XB K)))) ^ 2 := fun n =>
    abs_chJ_le (fun j hj => hR f.2 β j hj) (by positivity) (fun j hj hj' => hm f j hj hj') (Nat.lt_succ_iff.1 n.2)
  refine (n3_mk_le b).trans ?_
  by_cases hz : ∃ r, β r = 0
  · obtain ⟨r, hr⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr, norm_zero]), mul_zero, mul_zero, zero_mul, mul_zero]
    positivity
  push Not at hz
  have hnear : ∀ r, pdist x ((jSys K h.hL).posT m (is r)) ≤ dOrigin (XB K) := fun r => by rw [jSys_posT]; exact lab_near (hz r)
  refine mix_arith hC0 (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => norm_lab f _) hM (by positivity) hx0 ho0 (by linarith) ?_ ?_
  · have h1 : (pdist x 0 : ℝ) = (jSys K h.hL).nT m (is r₀) := by rw [hf]; rfl
    rw [h1]
    exact Finset.single_le_sum (f := fun r => (jSys K h.hL).nT m (is r)) (fun _ _ => (jSys K h.hL).nT_nonneg _ _) (Finset.mem_univ r₀)
  · have h3 : ∀ r s, dT (jSys K h.hL) (jSys K h.hL) m (is r) (is s) ≤ 2 * dOrigin (XB K) := fun r s => by
      have h4 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps ((jSys K h.hL).posT m (is r)) x ((jSys K h.hL).posT m (is s))
      rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps ((jSys K h.hL).posT m (is r)) x] at h4
      have h5 := (h4.trans (add_le_add (hnear r) (hnear s))).trans (le_of_eq (two_mul _).symm)
      unfold dT
      exact_mod_cast h5
    unfold ndS
    refine (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => h3 r s).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit hA H O hcc

/-! ## The limit -/

/-- A label of `ℤ⁴` in the term of `f`. -/
def labZ (K : Construction N ε) (f : Link ℤ) : JLab N → YL K
  | (.inl e, α) => if inTree K.b e then 0 else (0, rv (XB K) (coarseZ K.b f.1) e (lieBasis N α))
  | (.inr g, α) => (atLink g (lieBasis N α) f, 0)

theorem labZ_free (f : Link ℤ) {e : Link ℤ} (he : ¬ inTree K.b e) (α : LieIdx N) :
    labZ K f (.inl e, α) = (0, rv (XB K) (coarseZ K.b f.1) e (lieBasis N α)) := if_neg he

theorem tree_pr (m : ℕ) (e : Link ℤ) : inTreeT K.b (projLink (fS K Lc m) e) ↔ inTree K.b e :=
  (YMFlow.Lib.Torus.inTree_iff_inTreeT ⟨Lc m, fS_val K Lc m⟩ e).symm

theorem lab_ev (hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) (f : Link ℤ) (i : JLab N) :
    ∀ᶠ m in atTop, lab K (Lc m) (projLink (Lc m) f) ((jSys K hL).pr m i) = labZ K f i := by
  obtain ⟨e | g, α⟩ := i
  · by_cases he : inTree K.b e
    · refine Eventually.of_forall fun m => ?_
      rw [jSys_pr_inl, lab_tree ((tree_pr m e).2 he)]
      exact (if_pos he).symm
    · filter_upwards [bT_ev (fS_tendsto K hL) (fun _ : Fin 1 => ((e, α) : FLab N)) (coarseZ K.b f.1) (XB K)] with m hm
      rw [jSys_pr_inl, lab_fine _ fun h => he ((tree_pr m e).1 h)]
      have h2 : piX (coarsePt (fcp K (Lc m)) (projLink (Lc m) f).1) (XB K) (atLink (projLink (fS K Lc m) e) (lieBasis N α)) =
          rv (XB K) (coarseZ K.b f.1) e (lieBasis N α) :=
        (congrArg (fun x => piX x (XB K) (atLink (projLink (fS K Lc m) e) (lieBasis N α))) (coarsePt_proj (fcp K (Lc m)) f.1)).trans
          (congrArg Prod.fst (congrFun hm 0))
      exact (congrArg (Prod.mk 0) h2).trans (labZ_free f he α).symm
  · filter_upwards [projLink_eq_ev hL f g] with m hm
    rw [jSys_pr_inr, lab_coarse]
    refine Prod.ext ?_ rfl
    show atLink _ _ _ = atLink _ _ _
    unfold atLink
    by_cases hfg : f = g
    · rw [hfg, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hfg, Pi.single_eq_of_ne fun h => hfg (hm.1 h)]

/-- The limit of the path of the base point. -/
def pthZ (K : Construction N ε) (v w : ℕ → FLab N → ℝ) (f : Link ℤ) (j : ℕ) : YL K := (pZ v j f, rB (XB K) (coarseZ K.b f.1) (pZ w j))

include hA in
theorem pth_tendsto (f : Link ℤ) {j : ℕ} (hj : j ≤ 2) (hj' : 1 ≤ j) :
    Tendsto (fun m => jetV (pthm K UT A m (projLink (Lc m) f)) j) atTop (𝓝 (pthZ K (lnJ u) (ulim UZ u) f j)) := by
  obtain ⟨a, ha, hac⟩ := exists_rate h.c10
  have hl := hA (a / 2) (by positivity)
  have h1 := piX_tendsto h.hLf (Eventually.of_forall fun m => h.gam_smooth A m) (h.gam_UCvg hl (by positivity) (by linarith) hac)
    (coarseZ K.b f.1) (XB K) hj hj'
  have h2 : Tendsto (fun m => jetV (fun s : ℝ => s • A m) j (projLink (Lc m) f)) atTop (𝓝 (pZ (lnJ u) j f)) := by
    have h3 : Tendsto (fun m => ∑ α, crdJ (fun s : ℝ => s • A m) j ((fSys N h.hL).pr m (f, α)) • lieBasis N α) atTop
        (𝓝 (∑ α, lnJ u j (f, α) • lieBasis N α)) := tendsto_finsetSum _ fun α _ => (hl.UCvg j hj _).smul_const _
    refine h3.congr fun m => ?_
    rw [← (lieBasis N).sum_repr' (jetV (fun s : ℝ => s • A m) j (projLink (Lc m) f))]
    exact Finset.sum_congr rfl fun α _ => congrArg (· • lieBasis N α) (crd_jetV (line_smooth (A m)) hj hj' (projLink (Lc m) f, α)).symm
  refine (h2.prodMk_nhds h1).congr fun m => ?_
  rw [pthm, pth_jet (h.gam_smooth A m) _ hj]
  exact Prod.ext rfl (congrArg (fun x => piX x (XB K) (jetV (gam K UT A m) j)) (coarsePt_proj (fcp K (Lc m)) f.1).symm)

/-- The limit of a vertex with a slot at `f`. -/
def mxZ (K : Construction N ε) (v w : ℕ → FLab N → ℝ) (f : Link ℤ) {d : ℕ} (is : Fin d → JLab N) : T3 :=
  T3.mk fun n => chJ (RVe K f.2 fun r => labZ K f (is r)) (pthZ K v w f) n

include hA H O hcc in
/-- **The limit of the vertices with a coarse slot.** -/
theorem mix_lim {d : ℕ} (hd : d ≤ 7) (is : Fin d → JLab N) (r₀ : Fin d) (f : Link ℤ) (α : LieIdx N) (hf : is r₀ = (.inr f, α)) :
    Tendsto (fun m => VT K W0 (cc m) (A m) fun r => (jSys K h.hL).pr m (is r)) atTop (𝓝 (mxZ K (lnJ u) (ulim UZ u) f is)) := by
  have h1 : Tendsto (fun m => T3.mk fun n => chJ (RVe K f.2 fun r => labZ K f (is r)) (jetV (pthm K UT A m (projLink (Lc m) f))) n) atTop
      (𝓝 (mxZ K (lnJ u) (ulim UZ u) f is)) :=
    tends_mk (F := fun m n => chJ (RVe K f.2 fun r => labZ K f (is r)) (jetV (pthm K UT A m (projLink (Lc m) f))) n) fun n hn =>
      chJ_tendsto _ (fun j hj hj' => pth_tendsto h hA f hj hj') hn
  refine h1.congr' ?_
  filter_upwards [eventually_all.2 fun r => lab_ev h.hL f (is r)] with m hm
  rw [VT_mix H O (h.gam_smooth A m) (h.gam_zero H A m) (hcc m) hd _ r₀ (projLink (Lc m) f) α (by rw [hf]; rfl)]
  exact congrArg T3.mk (funext fun n => congrArg (fun β => chJ (RVe K f.2 β) (jetV (pthm K UT A m (projLink (Lc m) f))) n)
    (funext fun r => (hm r).symm))

end YMFlow.M3.Proofs.Retained
