module

public import YMFlow.M3.Proofs.Retained.TorS

/-!
# x.retained, stage D11: the torus identities along a coarse line as contractions

`eJ`: the basis of the free fine links and the coarse links, labelled by all joint labels (zero on the tree); `cJ` the coordinates.
Along `B₀ = sA` the equations of `y`, `z` and the derivatives of `F₀` are identities in `ℝ[s]/(s³)` between contractions of the vertices
`V2t`, `V3t`, `V4t` with the vectors `yJ`, `zJ` (`line_s1`, `line_s2`, `line3`, `line4`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc : ℕ+} {H : HaarChart N} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj}
  {θ : ContDiffBump (0 : Lie N)} {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {R Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℝ}

/-- The joint labels of a torus. -/
abbrev JT (K : Construction N ε) (Lc : ℕ+) : Type := (Link (Torus (K.fineSide Lc)) ⊕ Link (Torus Lc)) × LieIdx N

/-- The fields on the free fine links and on the coarse links. -/
abbrev XT (K : Construction N ε) (Lc : ℕ+) : Type := EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N)

/-- The basis. -/
def eJ (K : Construction N ε) (Lc : ℕ+) : JT K Lc → XT K Lc
  | (.inl e, α) => (if h : inTreeT K.b e then 0 else EuclideanSpace.single (⟨e, h⟩, α) 1, 0)
  | (.inr f, α) => (0, atLink f (lieBasis N α))

/-- The coordinates. -/
def cJ (K : Construction N ε) (Lc : ℕ+) (z : XT K Lc) : JT K Lc → ℝ
  | (.inl e, α) => if h : inTreeT K.b e then 0 else z.1 (⟨e, h⟩, α)
  | (.inr f, α) => inner ℝ (lieBasis N α) (z.2 f)

theorem ve_cJ (z : XT K Lc) : ve (eJ K Lc) (cJ K Lc z) = z := by
  have h1 : ∑ i : Link (Torus (K.fineSide Lc)) × LieIdx N, cJ K Lc z (.inl i.1, i.2) • eJ K Lc (.inl i.1, i.2) = (z.1, 0) := by
    have e1 : ∀ i : Link (Torus (K.fineSide Lc)) × LieIdx N, cJ K Lc z (.inl i.1, i.2) • eJ K Lc (.inl i.1, i.2) =
        ((if h : inTreeT K.b i.1 then 0 else z.1 (⟨i.1, h⟩, i.2) • EuclideanSpace.single (⟨i.1, h⟩, i.2) (1 : ℝ) :
          EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)), (0 : Field (Torus Lc) (Lie N))) := fun i => by
      by_cases h : inTreeT K.b i.1
      · simp only [cJ, eJ, dif_pos h, zero_smul]; rfl
      · simp only [cJ, eJ, dif_neg h]; exact Prod.ext rfl (smul_zero _)
    simp only [e1]
    refine Prod.ext ?_ (by rw [Prod.snd_sum]; simp)
    rw [Prod.fst_sum]
    ext q
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (q.1.1, q.2)]
    · rw [dif_neg q.1.2]; simp
    · rintro ⟨e, α⟩ - hne
      by_cases h : inTreeT K.b e
      · simp [h]
      · have : q ≠ (⟨e, h⟩, α) := fun hq => hne (by rw [hq])
        simp [h, this]
    · simp
  have h2 : ∑ i : Link (Torus Lc) × LieIdx N, cJ K Lc z (.inr i.1, i.2) • eJ K Lc (.inr i.1, i.2) = (0, z.2) := by
    refine Prod.ext (by rw [Prod.fst_sum]; simp [eJ]) ?_
    rw [Prod.snd_sum, Fintype.sum_prod_type]
    funext f
    rw [Finset.sum_apply, Finset.sum_eq_single f]
    · rw [Finset.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl fun α _ => ?_) ((lieBasis N).sum_repr' (z.2 f))
      simp [cJ, eJ, atLink]
    · intro g _ hg
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun α _ => by simp [cJ, eJ, atLink, hg.symm]
    · simp
  unfold ve
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  simp

theorem cJ_c2 {z : ℝ → XT K Lc} (h : ContDiffAt ℝ 2 z 0) (i : JT K Lc) : C2 fun s => cJ K Lc (z s) i := by
  obtain ⟨e | f, α⟩ := i
  · by_cases he : inTreeT K.b e
    · simp only [cJ, dif_pos he]; exact contDiffAt_const
    · simp only [cJ, dif_neg he]
      exact contDiffAt_euclidean.1 h.fst (⟨e, he⟩, α)
  · exact contDiffAt_const.inner ℝ (contDiffAt_pi.1 h.snd f)

/-! ## The vertices and the vectors along a line -/

/-- The second derivatives of the action along the line. -/
def V2t (K : Construction N ε) (W0 : LocalAction N c Cj) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (A : Field (Torus Lc) (Lie N)) (b a : JT K Lc) : T3 := tT fun s => D2 (Phs K W0 (cc (s • A)) (s • A)) 0 (eJ K Lc a) (eJ K Lc b)

/-- The third derivatives. -/
def V3t (K : Construction N ε) (W0 : LocalAction N c Cj) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (A : Field (Torus Lc) (Lie N)) (i a b : JT K Lc) : T3 :=
  tT fun s => D3 (Phs K W0 (cc (s • A)) (s • A)) 0 (eJ K Lc i) (eJ K Lc b) (eJ K Lc a)

/-- The fourth derivatives. -/
def V4t (K : Construction N ε) (W0 : LocalAction N c Cj) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (A : Field (Torus Lc) (Lie N)) (i j a b : JT K Lc) : T3 :=
  tT fun s => D4 (Phs K W0 (cc (s • A)) (s • A)) 0 (eJ K Lc i) (eJ K Lc j) (eJ K Lc b) (eJ K Lc a)

/-- The vector `y_b` along the line. -/
def yJ (K : Construction N ε) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (A b : Field (Torus Lc) (Lie N)) : JT K Lc → T3 := jv fun s => cJ K Lc (yT K cc (cc (s • A)) (s • A) b)

/-- The vector `z_{bc}` along the line. -/
def zJ (K : Construction N ε) (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (A b b' : Field (Torus Lc) (Lie N)) : JT K Lc → T3 := jv fun s => cJ K Lc (zT K cc (cc (s • A)) (s • A) b b')

/-- The setting on one torus. -/
structure TorL (H : HaarChart N) (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (θ : ContDiffBump (0 : Lie N))
    (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (R Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))) (r₀ r₁ ρ₀ lam ρ : ℝ) : Prop where
  S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) R Kc r₀ r₁ ρ₀ lam
  O : LgOk N ρ
  hy : ∀ e, ‖extL K.b (K.fineSide Lc) (cc 0) e‖ < ρ
  hθ : ∀ e, ‖extL K.b (K.fineSide Lc) (cc 0) e‖ < θ.rIn

variable (T : TorL H K W θ cc R Kc r₀ r₁ ρ₀ lam ρ) (A : Field (Torus Lc) (Lie N))

include T

theorem TorL.r1 : 0 < r₁ := T.S.hr₀.trans T.S.hr

/-- The conditions on the base point hold near `s = 0`. -/
theorem TorL.near {r : ℝ} (hr : 0 < r) : ∀ᶠ s : ℝ in 𝓝 0, (∀ f, ‖(s • A) f‖ < ρ) ∧ ‖s • A‖ < r₁ ∧ ‖s • A‖ < r ∧
    (∀ e, ‖extL K.b (K.fineSide Lc) (cc (s • A)) e‖ < ρ) ∧ ∀ e, ‖extL K.b (K.fineSide Lc) (cc (s • A)) e‖ < θ.rIn := by
  have h0 : Tendsto (fun s : ℝ => s • A) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => s • A := by fun_prop
    simpa using this.tendsto 0
  have hn : ∀ {x : ℝ}, 0 < x → ∀ᶠ s : ℝ in 𝓝 0, ‖s • A‖ < x := fun hx => h0.norm.eventually (gt_mem_nhds (by simpa using hx))
  have hc : Tendsto (fun s : ℝ => cc (s • A)) (𝓝 0) (𝓝 (cc 0)) := (T.S.hc.continuous.tendsto 0).comp h0
  filter_upwards [hn T.O.pos, hn T.r1, hn hr, hc.eventually (near_lt T.hy), hc.eventually (near_lt T.hθ)] with s h1 h2 h3 h4 h5
  exact ⟨fun f => (norm_le_pi_norm _ f).trans_lt h1, h2, h3, h4, h5⟩

theorem TorL.cht : ∀ᶠ s : ℝ in 𝓝 0, ChT K W θ cc (cc (s • A)) (s • A) := by
  filter_upwards [T.near A one_pos] with s h
  exact chg_tor T.S T.O h.1 h.2.1 h.2.2.2.1 h.2.2.2.2

theorem TorL.y2 (b : Field (Torus Lc) (Lie N)) (i : JT K Lc) : C2 fun s => cJ K Lc (yT K cc (cc (s • A)) (s • A) b) i :=
  cJ_c2 (line_c2 (yT_sm T.O T.S.hc T.hy b) A) i

theorem TorL.z2 (b b' : Field (Torus Lc) (Lie N)) (i : JT K Lc) : C2 fun s => cJ K Lc (zT K cc (cc (s • A)) (s • A) b b') i :=
  cJ_c2 (line_c2 (zT_sm T.O T.S.hc T.hy b b') A) i

theorem TorL.d2 (u v) : C2 fun s => D2 (Phs K (W 0) (cc (s • A)) (s • A)) 0 u v := line_c2 (phs_d2 T.O T.S.hc T.hy T.S.hφ T.hθ u v) A

theorem TorL.d3 (u v w) : C2 fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 u v w := line_c2 (phs_d3 T.O T.S.hc T.hy T.S.hφ T.hθ u v w) A

theorem TorL.d4 (u v w t) : C2 fun s => D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0 u v w t := line_c2 (phs_d4 T.O T.S.hc T.hy T.S.hφ T.hθ u v w t) A

omit T in
theorem eJ_fine (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) : ∃ v, eJ K Lc (.inl e, α) = (v, 0) := ⟨_, rfl⟩

/-- **`y_b` is on shell.** -/
theorem TorL.line_s1 (b : Field (Torus Lc) (Lie N)) (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) :
    mv (V2t K (W 0) cc A) (yJ K cc A b) (.inl e, α) = 0 := by
  have h := (jet_bil1 (e := eJ K Lc) (T := fun s => D2 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => bil_D2 _ _) (fun i j => T.d2 A _ _)
    (T.y2 A b) (.inl e, α)).2
  refine h.symm.trans ?_
  rw [tT_congr (g := fun _ => 0) ?_, tT_zero]
  filter_upwards [T.cht A] with s C
  rw [ve_cJ]
  obtain ⟨v, hv⟩ := eJ_fine (K := K) e α
  rw [hv]; exact jet_s1 C b v

/-- **The equation of `z`.** -/
theorem TorL.line_s2 (b b' : Field (Torus Lc) (Lie N)) (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) :
    mv (cx (yJ K cc A b) (V3t K (W 0) cc A)) (yJ K cc A b') (.inl e, α) + mv (V2t K (W 0) cc A) (zJ K cc A b b') (.inl e, α) = 0 := by
  have h := jet_bil1 (e := eJ K Lc) (T := fun s => D2 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => bil_D2 _ _) (fun i j => T.d2 A _ _)
    (T.z2 A b b') (.inl e, α)
  have h3 := jet_tri2 (e := eJ K Lc) (T := fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => tri_D3 _ _) (fun i j k => T.d3 A _ _ _)
    (T.y2 A b) (T.y2 A b') (.inl e, α)
  refine (congrArg₂ (· + ·) h3.2.symm h.2.symm).trans ?_
  rw [← tT_add h3.1 h.1, tT_congr (g := fun _ => 0) ?_, tT_zero]
  filter_upwards [T.cht A] with s C
  rw [ve_cJ, ve_cJ, ve_cJ]
  obtain ⟨v, hv⟩ := eJ_fine (K := K) e α
  rw [hv]; exact jet_s2 C b b' v

variable {F : Field (Torus Lc) (SU N) → ℝ} {r κ κ' : ℝ} (hr : 0 < r)
  (hF : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r, F (expField B) - κ = phiT K (W 0) Lc θ (cc B, B) - κ')

include hr hF

/-- **The third derivatives of `F₀` along the line.** -/
theorem TorL.line3 (a b d : Field (Torus Lc) (Lie N)) : (tT fun s => D3 (fun B => F (expMul B (expField (s • A)))) 0 a b d) =
    pr (mv (cx (yJ K cc A a) (V3t K (W 0) cc A)) (yJ K cc A b)) (yJ K cc A d) := by
  refine Eq.trans (tT_congr ?_) (jet_tri (e := eJ K Lc) (T := fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => tri_D3 _ _)
    (fun i j k => T.d3 A _ _ _) (T.y2 A a) (T.y2 A b) (T.y2 A d))
  filter_upwards [T.cht A, T.near A hr] with s C hs
  rw [ve_cJ, ve_cJ, ve_cJ]
  exact jet3 C T.O hs.1 hs.2.2.1 hF a b d

/-- **The fourth derivatives of `F₀` along the line.** -/
theorem TorL.line4 (a b d e : Field (Torus Lc) (Lie N)) : (tT fun s => D4 (fun B => F (expMul B (expField (s • A)))) 0 a b d e) =
    pr (mv (cx (ox (yJ K cc A a) (yJ K cc A b)) fun p => V4t K (W 0) cc A p.1 p.2) (yJ K cc A d)) (yJ K cc A e) +
      pr (mv (cx (zJ K cc A a b) (V3t K (W 0) cc A)) (yJ K cc A d)) (yJ K cc A e) +
      pr (mv (cx (yJ K cc A b) (V3t K (W 0) cc A)) (zJ K cc A a d)) (yJ K cc A e) +
      pr (mv (cx (yJ K cc A a) (V3t K (W 0) cc A)) (zJ K cc A b d)) (yJ K cc A e) := by
  have q := jet_qua (e := eJ K Lc) (T := fun s => D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => qua_D4 _ _)
    (fun i j k l => T.d4 A _ _ _ _) (T.y2 A a) (T.y2 A b) (T.y2 A d) (T.y2 A e)
  have t : ∀ {u v w : ℝ → JT K Lc → ℝ}, (∀ i, C2 fun s => u s i) → (∀ i, C2 fun s => v s i) → (∀ i, C2 fun s => w s i) →
      C2 (fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (u s)) (ve (eJ K Lc) (v s)) (ve (eJ K Lc) (w s))) ∧
      (tT fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (u s)) (ve (eJ K Lc) (v s)) (ve (eJ K Lc) (w s))) =
        pr (mv (cx (jv u) (V3t K (W 0) cc A)) (jv v)) (jv w) := fun hu hv hw =>
    ⟨(jet_lin (T := fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) _) (ve (eJ K Lc) _)) (fun s => ((tri_D3 _ _).l2 _).l2 _)
      (fun i => (jet_tri2 (e := eJ K Lc) (T := fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => tri_D3 _ _)
        (fun i j k => T.d3 A _ _ _) hu hv i).1) hw).1,
    jet_tri (e := eJ K Lc) (T := fun s => D3 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => tri_D3 _ _) (fun i j k => T.d3 A _ _ _) hu hv hw⟩
  have q1 := t (T.z2 A a b) (T.y2 A d) (T.y2 A e)
  have q2 := t (T.y2 A b) (T.z2 A a d) (T.y2 A e)
  have q3 := t (T.y2 A a) (T.z2 A b d) (T.y2 A e)
  have q0 : C2 fun s => D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) (cJ K Lc (yT K cc (cc (s • A)) (s • A) a)))
      (ve (eJ K Lc) (cJ K Lc (yT K cc (cc (s • A)) (s • A) b))) (ve (eJ K Lc) (cJ K Lc (yT K cc (cc (s • A)) (s • A) d)))
      (ve (eJ K Lc) (cJ K Lc (yT K cc (cc (s • A)) (s • A) e))) :=
    (jet_lin (T := fun s => D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0 (ve (eJ K Lc) _) (ve (eJ K Lc) _) (ve (eJ K Lc) _))
      (fun s => (((qua_D4 _ _).l2 _).l2 _).l2 _) (fun i => (jet_bil1 (e := eJ K Lc) (T := fun s => D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0
        (ve (eJ K Lc) _) (ve (eJ K Lc) _)) (fun s => ((qua_D4 _ _).l2 _).l2 _) (fun i j => (jet_qua2 (e := eJ K Lc)
          (T := fun s => D4 (Phs K (W 0) (cc (s • A)) (s • A)) 0) (fun s => qua_D4 _ _) (fun i j k l => T.d4 A _ _ _ _) (T.y2 A a) (T.y2 A b) j i).1)
        (T.y2 A d) i).1) (T.y2 A e)).1
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) q q1.2) q2.2) q3.2)
  rw [← tT_add q0 q1.1, ← tT_add (q0.add q1.1) q2.1, ← tT_add ((q0.add q1.1).add q2.1) q3.1]
  refine tT_congr ?_
  filter_upwards [T.cht A, T.near A hr] with s C hs
  simp only [ve_cJ]
  exact jet4 C T.O hs.1 hs.2.2.1 hF a b d e

end YMFlow.M3.Proofs.Retained
