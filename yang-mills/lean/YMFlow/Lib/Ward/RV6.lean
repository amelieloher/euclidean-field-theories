module

public import YMFlow.Lib.Ward.RV5

/-!
# YMFlow.Lib.Ward.RV6

Library subject `Ward`: the derivatives of `𝒟` are vertices.

* `dec_of_finite`: the decay of a vertex of finite range.
* `GVF`: covariant gauge vector fields `v k φ t`; `gvf_one` (one lattice), `gvf_joint` (the joint space).
* `dSlots D`: a function `D k φ is` of a field label, a gauge label and field labels as a function of the configurations of the
  slots `0` (the value), `1` (the gauge label), `2, 3, …` (the derivatives); zero if a slot has a site of the other kind.
* `jointDVert b X`: `𝒟, 𝒟_i, 𝒟_ij, …` on the joint space as a function of the slots; `vok_jointDVert`, `isVertex_jointDVert`,
  `isVertex_jointDVert_perm` (every order of the slots); `vok_DVert` on one lattice.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3
open YMFlow.Lib.Taylor (phT dD SmL sliceX fieldsL atI extK SliceNhd ww)
open YMFlow.Lib.SUChart (Ex matActLin)
variable {N : ℕ}

/-! ## Finite range -/

/-- The decay of a vertex which is zero except at finitely many configurations with a given site in a given slot. -/
theorem dec_of_finite {S : Type} {dS : SiteData S} {m : ℕ} {V : (Fin m → S × LieIdx N) → T3}
    (hf : ∀ (r₀ : Fin m) (s₀ : S), {s : Fin m → S | s r₀ = s₀ ∧ ∃ α : Fin m → LieIdx N, V (fun r => (s r, α r)) ≠ 0}.Finite)
    (c : ℝ) (r₀ : Fin m) (s₀ : S) : ∃ C : ℝ, ∀ (s : Fin m → S) (α : Fin m → LieIdx N), s r₀ = s₀ → ∀ r,
      n3 (V fun r => (s r, α r)) ≤ C * Real.exp (-(c * enorm4 (dS.pos (s r) - dS.pos s₀))) := by
  classical
  obtain ⟨C, hC⟩ := YMFlow.Lib.Taylor.bdd_of_fin (fun q : (Fin m → S) × (Fin m → LieIdx N) × Fin m =>
    if q.1 r₀ = s₀ then n3 (V fun r => (q.1 r, q.2.1 r)) * Real.exp (c * enorm4 (dS.pos (q.1 q.2.2) - dS.pos s₀)) else 0)
    ((hf r₀ s₀).prod Set.finite_univ) fun q hq => by
      split_ifs with h
      · have : V (fun r => (q.1 r, q.2.1 r)) = 0 := by
          by_contra q'
          exact hq ⟨⟨h, _, q'⟩, trivial⟩
        rw [this, n3_zero, zero_mul]
      · rfl
  refine ⟨C, fun s α hs r => ?_⟩
  have := hC (s, α, r)
  rw [if_pos hs] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact this

/-- A linear combination of functions. -/
theorem dD_lsum {Ix ι : Type} [DecidableEq Ix] [Fintype ι] (c : ι → ℝ) {F : ι → (Ix → Lie N) → ℝ} {l : List (Ix × Lie N)}
    (h : ∀ i, SmL l.length (F i) 0 l) : dD (fun A => ∑ i, c i * F i A) 0 l = ∑ i, c i * dD (F i) 0 l := by
  have h' : ∀ i, SmL l.length (fun A => c i * F i A) 0 l := fun i => ContDiffAt.mul contDiffAt_const (h i)
  rw [YMFlow.Lib.Taylor.dD_sum _ _ _ _ fun i _ => h' i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : sliceX (fun A => c i * F i A) 0 (fieldsL l) = c i • sliceX (F i) 0 (fieldsL l) := rfl
  rw [YMFlow.Lib.Taylor.dD_eq, YMFlow.Lib.Taylor.dD_eq, e, iteratedFDeriv_const_smul_apply (h i)]
  rfl

/-! ## Covariant gauge vector fields -/

/-- The gauge vector fields `v k φ t` of a space of fields: of finite range, smooth near `0`, covariant under the magnetic
translations and under `exp(x ad_X)`. -/
structure GVF {Ix : Type} (X : Lie N) (dF : SiteData Ix) (dG : SiteData (Pt ℤ)) (supp : Pt ℤ → Finset Ix)
    (v : Ix → GLab N → ℝ → Lie N → Lie N) : Prop where
  off : ∀ k φ t, k ∉ supp φ.1 → v k φ t = fun _ => 0
  fin : ∀ k, {x | k ∈ supp x}.Finite
  sm : ∀ k φ t (n : ℕ), ContDiffAt ℝ n (v k φ t) 0
  sm0 : ∀ k φ (n : ℕ), ContDiffAt ℝ n (fun q : ℝ × Lie N => v k φ q.1 q.2) (0, 0)
  cv : ∀ u k x β t, ∀ᶠ Y in 𝓝 (0 : Lie N), v (dF.shift u k) (dG.shift u x, β) t Y =
    matActLin (phT X t u (dF.pos k)).transpose (∑ d, phT X t u (dG.pos x) d β • v k (x, d) t (matActLin (phT X t u (dF.pos k)) Y))
  rot : ∀ (r : ℝ) k x β t, ∀ᶠ Y in 𝓝 (0 : Lie N), v k (x, β) t Y =
    matActLin (Ex X r).transpose (∑ d, Ex X r d β • v k (x, d) t (matActLin (Ex X r) Y))

namespace GVF

variable {Ix : Type} [DecidableEq Ix] {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} (h : GVF X dF dG supp v)

include h

theorem loc_sm (k : Ix) (φ : GLab N) (t : ℝ) (a : LieIdx N) (n : ℕ) :
    ContDiffAt ℝ n (locF {k} fun A : Ix → Lie N => inner ℝ (lieBasis N a) (v k φ t (A k))) 0 := by
  have h1 : ContDiffAt ℝ n (v k φ t) ((fun b : ({k} : Finset Ix) → Lie N => extK {k} b k) 0) := by
    show ContDiffAt ℝ n _ (extK {k} 0 k)
    rw [YMFlow.Lib.Taylor.extK_zero]; exact h.sm k φ t n
  have h2 : ContDiff ℝ n (fun b : ({k} : Finset Ix) → Lie N => extK {k} b k) :=
    (contDiff_extK {k} k).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  exact contDiffAt_const.inner ℝ (ContDiffAt.comp (g := v k φ t) 0 h1 h2.contDiffAt)

omit h [DecidableEq Ix] in
theorem loc_dep (k : Ix) (φ : GLab N) (t : ℝ) (a : LieIdx N) (A A' : Ix → Lie N) (hA : ∀ i ∈ ({k} : Finset Ix), A i = A' i) :
    inner ℝ (lieBasis N a) (v k φ t (A k)) = inner ℝ (lieBasis N a) (v k φ t (A' k)) := by
  rw [hA k (Finset.mem_singleton_self k)]

/-- The derivatives are smooth in `t`. -/
theorem cd (l : List (Ix × LieIdx N)) (k : Ix × LieIdx N) (φ : GLab N) : ContDiffAt ℝ 2 (vDl v l k φ) 0 := by
  have e : vDl v l k φ = fun t => iteratedFDeriv ℝ (l.map dL).length
      (fun y => (fun q : ℝ × (Fin (l.map dL).length → ℝ) => inner ℝ (lieBasis N k.2)
        (v k.1 φ q.1 (∑ i, q.2 i • fieldsL (l.map dL) i k.1))) (t, y)) 0 (YMFlow.Lib.Misc.ev _) := by
    funext t
    unfold vDl
    rw [YMFlow.Lib.Taylor.dD_eq]
    refine congrArg (fun f : (Fin (l.map dL).length → ℝ) → ℝ => iteratedFDeriv ℝ _ f 0 (YMFlow.Lib.Misc.ev _)) (funext fun y => ?_)
    show inner ℝ _ (v k.1 φ t ((0 + ∑ i, y i • fieldsL (l.map dL) i) k.1)) = _
    simp [Finset.sum_apply]
  rw [e]
  refine contDiffAt_iter_partial (G := fun q : ℝ × (Fin (l.map dL).length → ℝ) => inner ℝ (lieBasis N k.2)
        (v k.1 φ q.1 (∑ i, q.2 i • fieldsL (l.map dL) i k.1))) (fun n => ?_) _ 2 _
  have h1 : ContDiff ℝ n (fun q : ℝ × (Fin (l.map dL).length → ℝ) => (q.1, ∑ i, q.2 i • fieldsL (l.map dL) i k.1)) :=
    contDiff_fst.prodMk (ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).smul contDiff_const)
  have h2 : ContDiffAt ℝ n (fun q : ℝ × Lie N => v k.1 φ q.1 q.2)
      ((fun q : ℝ × (Fin (l.map dL).length → ℝ) => (q.1, ∑ i, q.2 i • fieldsL (l.map dL) i k.1)) (0, 0)) := by
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    exact h.sm0 k.1 φ n
  exact contDiffAt_const.inner ℝ (ContDiffAt.comp (g := fun q : ℝ × Lie N => v k.1 φ q.1 q.2)
    (f := fun q : ℝ × (Fin (l.map dL).length → ℝ) => (q.1, ∑ i, q.2 i • fieldsL (l.map dL) i k.1)) (0, 0) h2 h1.contDiffAt)

/-- The derivatives in transformed slots. -/
theorem tr {σ : Ix → Ix} (hσ : Function.Injective σ) {M : Ix → LieEnd N} {Q : LieEnd N} {k : Ix} {x x' : Pt ℤ} {t : ℝ}
    {β : LieIdx N} (hv : ∀ᶠ Y in 𝓝 (0 : Lie N), v (σ k) (x', β) t Y =
      matActLin (M k).transpose (∑ d, Q d β • v k (x, d) t (matActLin (M k) Y)))
    {l : ℕ} (s : Fin l → Ix) (α : Fin l → LieIdx N) (a : LieIdx N) :
    vDl v (List.ofFn fun r => (σ (s r), α r)) (σ k, a) (x', β) t = ∑ a', ∑ d, ∑ γ : Fin l → LieIdx N,
      (M k a' a * (Q d β * ∏ r, M (s r) (γ r) (α r))) * vDl v (List.ofFn fun r => (s r, γ r)) (k, a') (x, d) t := by
  classical
  let F : LieIdx N × LieIdx N → (Ix → Lie N) → ℝ := fun p A => inner ℝ (lieBasis N p.1) (v k (x, p.2) t (A k))
  have dep : ∀ A A' : Ix → Lie N, (∀ i ∈ ({k} : Finset Ix), A i = A' i) →
      ∑ p, (M k p.1 a * Q p.2 β) * F p A = ∑ p, (M k p.1 a * Q p.2 β) * F p A' := fun A A' hA =>
    Finset.sum_congr rfl fun p _ => congrArg _ (loc_dep k _ t p.1 A A' hA)
  have hs : ∀ n : ℕ, ContDiffAt ℝ n (locF {k} fun A : Ix → Lie N => ∑ p, (M k p.1 a * Q p.2 β) * F p A) 0 := fun n =>
    ContDiffAt.sum fun p _ => contDiffAt_const.mul (h.loc_sm k (x, p.2) t p.1 n)
  have e := loc_cov dep hs (F' := fun A => inner ℝ (lieBasis N a) (v (σ k) (x', β) t (A (σ k)))) (M := M) hσ
    (sliceNhd_coord (σ k) hv) (fun A hA => by
      have hA' : v (σ k) (x', β) t (A (σ k)) = _ := hA
      show inner ℝ _ (v (σ k) (x', β) t (A (σ k))) = _
      rw [hA', inner_matAct_tr, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [inner_smul_right, ← mul_assoc]) s α
  unfold vDl
  simp only [map_dL_ofFn]
  refine e.trans ?_
  have e2 : ∀ γ : Fin l → LieIdx N, dD (fun A => ∑ p, (M k p.1 a * Q p.2 β) * F p A) 0 (List.ofFn fun i => (s i, lieBasis N (γ i))) =
      ∑ p, (M k p.1 a * Q p.2 β) * dD (F p) 0 (List.ofFn fun i => (s i, lieBasis N (γ i))) := fun γ =>
    dD_lsum _ fun p => loc_slice_smooth (loc_dep k _ t p.1) (h.loc_sm k (x, p.2) t p.1) _ _
  simp only [e2, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun γ _ => ?_
  ring

/-- The derivatives in the direction of another coordinate. -/
theorem off_link {l : ℕ} (s : Fin l → Ix) (α : Fin l → LieIdx N) (k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) {r : Fin l}
    (hr : s r ≠ k.1) : vDl v (List.ofFn fun r => (s r, α r)) k φ t = 0 := by
  unfold vDl
  rw [map_dL_ofFn]
  exact loc_off (loc_dep k.1 φ t k.2) (h.loc_sm k.1 φ t k.2) s _ (i := r) (by simpa using hr)

theorem off_supp (l : List (Ix × LieIdx N)) (k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) (hk : k.1 ∉ supp φ.1) : vDl v l k φ t = 0 := by
  unfold vDl
  rw [h.off k.1 φ t hk, YMFlow.Lib.Taylor.dD_eq]
  have e : sliceX (fun _ : Ix → Lie N => inner ℝ (lieBasis N k.2) (0 : Lie N)) 0 (fieldsL (l.map dL)) = 0 :=
    funext fun _ => inner_zero_right _
  rw [e, iteratedFDeriv_zero]; rfl

end GVF

/-! ## The slots -/

section Slots

variable {Ix : Type} {l : ℕ}

/-- The configuration of the sites: a field site, a gauge site, field sites. -/
def mkS (k : Ix) (x : Pt ℤ) (s : Fin l → Ix) : Fin (l + 2) → Ix ⊕ Pt ℤ := Fin.cons (.inl k) (Fin.cons (.inr x) fun r => .inl (s r))

/-- A function of a field label, a gauge label and field labels as a function of the configurations of the slots. -/
def dSlots {R : Type*} [Zero R] (D : Ix × LieIdx N → GLab N → (Fin l → Ix × LieIdx N) → R)
    (cfg : Fin (l + 2) → (Ix ⊕ Pt ℤ) × LieIdx N) : R :=
  match (cfg 0).1, (cfg 1).1 with
  | .inl k, .inr x => extS Sum.inl (D (k, (cfg 0).2) (x, (cfg 1).2)) fun r => cfg r.succ.succ
  | _, _ => 0

theorem dSlots_mk {R : Type*} [Zero R] (D : Ix × LieIdx N → GLab N → (Fin l → Ix × LieIdx N) → R) (k : Ix) (x : Pt ℤ)
    (s : Fin l → Ix) (α : Fin (l + 2) → LieIdx N) :
    dSlots D (fun r => (mkS k x s r, α r)) = D (k, α 0) (x, α 1) fun r => (s r, α r.succ.succ) :=
  extS_apply Sum.inl_injective (D (k, α 0) (x, α 1)) s fun r => α r.succ.succ

/-- The value at a field label, a gauge label and field labels. -/
theorem dSlots_cons {R : Type*} [Zero R] (D : Ix × LieIdx N → GLab N → (Fin l → Ix × LieIdx N) → R) (k : Ix × LieIdx N)
    (φ : GLab N) (is : Fin l → Ix × LieIdx N) :
    dSlots D (Fin.cons (.inl k.1, k.2) (Fin.cons (.inr φ.1, φ.2) fun r => (.inl (is r).1, (is r).2))) = D k φ is :=
  extS_apply Sum.inl_injective (D k φ) (fun r => (is r).1) fun r => (is r).2

theorem dSlots_cases (s : Fin (l + 2) → Ix ⊕ Pt ℤ) : (∃ k x s', s = mkS k x s') ∨
    ∀ {R : Type} [Zero R] (D : Ix × LieIdx N → GLab N → (Fin l → Ix × LieIdx N) → R) (α : Fin (l + 2) → LieIdx N),
      dSlots D (fun r => (s r, α r)) = 0 := by
  cases h0 : s 0 with
  | inr y => exact .inr fun D α => by simp only [dSlots, h0]
  | inl k =>
    cases h1 : s 1 with
    | inl y => exact .inr fun D α => by simp only [dSlots, h0, h1]
    | inr x =>
      by_cases q : ∃ s' : Fin l → Ix, ∀ r, Sum.inl (s' r) = s r.succ.succ
      · obtain ⟨s', hs⟩ := q
        refine .inl ⟨k, x, s', funext fun r => ?_⟩
        refine Fin.cases h0 (fun r => ?_) r
        exact Fin.cases h1 (fun r => (hs r).symm) r
      · refine .inr fun D α => ?_
        simp only [dSlots, h0, h1]
        exact extS_off _ q

theorem sum_cons2 {I M : Type*} [Fintype I] [AddCommMonoid M] (f : (Fin (l + 2) → I) → M) :
    ∑ β, f β = ∑ a, ∑ d, ∑ γ : Fin l → I, f (Fin.cons a (Fin.cons d γ)) := by
  rw [← (Fin.consEquiv fun _ : Fin (l + 2) => I).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin (l + 1) => I).sum_comp, Fintype.sum_prod_type]
  rfl

end Slots

/-- **The derivatives of covariant gauge vector fields**, every order: covariant, invariant under `exp(x ad_X)`, of finite range. -/
theorem GVF.vok {Ix : Type} [DecidableEq Ix] {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
    {v : Ix → GLab N → ℝ → Lie N → Lie N} (h : GVF X dF dG supp v) (hF : SOk dF) {dS : SiteData (Ix ⊕ Pt ℤ)}
    (pl : ∀ k, dS.pos (.inl k) = dF.pos k) (pr : ∀ x, dS.pos (.inr x) = dG.pos x)
    (sl : ∀ u k, dS.shift u (.inl k) = .inl (dF.shift u k)) (sr : ∀ u x, dS.shift u (.inr x) = .inr (dG.shift u x)) (l : ℕ) :
    VOk X dS fun (_ : Unit) (cfg : Fin (l + 2) → (Ix ⊕ Pt ℤ) × LieIdx N) =>
      tT fun t => dSlots (fun k φ (is : Fin l → Ix × LieIdx N) => vDl v (List.ofFn is) k φ t) cfg := by
  classical
  have mkSh : ∀ u k x (s : Fin l → Ix), (fun r => dS.shift u (mkS k x s r)) = mkS (dF.shift u k) (dG.shift u x) fun r => dF.shift u (s r) :=
    fun u k x s => funext fun r => by
      refine Fin.cases (sl u k) (fun r => ?_) r
      exact Fin.cases (sr u x) (fun r => sl u (s r)) r
  refine VOk.of_fun (fun cfg => ?_) (fun u s α => Eventually.of_forall fun t => ?_) (fun x s α => Eventually.of_forall fun t => ?_)
    ⟨1, one_pos, dec_of_finite (V := fun cfg => tT fun t => dSlots (fun k φ (is : Fin l → Ix × LieIdx N) => vDl v (List.ofFn is) k φ t) cfg)
      (fun r₀ s₀ => ?_) 1⟩
  · obtain ⟨k, x, s, e⟩ | e := dSlots_cases (N := N) (l := l) fun r => (cfg r).1
    · have : cfg = fun r => (mkS k x s r, (cfg r).2) := by rw [← e]
      rw [this]
      simp only [dSlots_mk]
      exact h.cd _ _ _
    · have : ∀ t, dSlots (fun k φ (is : Fin l → Ix × LieIdx N) => vDl v (List.ofFn is) k φ t) cfg = 0 := fun t => e _ fun r => (cfg r).2
      simp only [this]
      exact contDiffAt_const
  · obtain ⟨k, x, s, rfl⟩ | e := dSlots_cases (N := N) s
    · have e1 := mkSh u k x s
      have e2 : (fun r => (dS.shift u (mkS k x s r), α r)) =
          fun r => (mkS (dF.shift u k) (dG.shift u x) (fun r => dF.shift u (s r)) r, α r) :=
        funext fun r => Prod.ext (congrFun e1 r) rfl
      simp only [e2, dSlots_mk, sum_cons2, Fin.prod_univ_succ]
      refine (h.tr (M := fun i => phT X t u (dF.pos i)) (Q := phT X t u (dG.pos x)) (hF.bij u).1 (h.cv u k x (α 1) t) s
        (fun r => α r.succ.succ) (α 0)).trans ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun γ _ => ?_
      show _ = phT X t u (dS.pos (.inl k)) a (α 0) * (phT X t u (dS.pos (.inr x)) d (α 1) *
        ∏ r, phT X t u (dS.pos (.inl (s r))) (γ r) (α r.succ.succ)) * _
      simp only [pl, pr]
      rfl
    · simp only [e, mul_zero, Finset.sum_const_zero]
      obtain ⟨k, x, s', e'⟩ | e' := dSlots_cases (N := N) fun r => dS.shift u (s r)
      · obtain ⟨k₁, x₁, s₁, q⟩ : ∃ k x s', s = mkS k x s' := by
          have hi : ∀ r, dS.shift u (s r) = mkS k x s' r := fun r => congrFun e' r
          have g : ∀ r y, dS.shift u (s r) = .inl y → ∃ y', s r = .inl y' := fun r y hy => by
            cases q : s r with
            | inl y' => exact ⟨y', rfl⟩
            | inr y' => rw [q, sr] at hy; cases hy
          obtain ⟨k₁, h1⟩ := g 0 k (hi 0)
          have h2 : ∃ x₁, s 1 = .inr x₁ := by
            cases q : s 1 with
            | inr y' => exact ⟨y', rfl⟩
            | inl y' => have := hi 1; rw [q, sl] at this; cases this
          obtain ⟨x₁, h2⟩ := h2
          choose s₁ h3 using fun r : Fin l => g r.succ.succ (s' r) (hi r.succ.succ)
          exact ⟨k₁, x₁, s₁, funext fun r => Fin.cases h1 (fun r => Fin.cases h2 h3 r) r⟩
        have z := e (R := ℝ) (fun _ _ _ => 1) α
        rw [q, dSlots_mk] at z
        exact absurd z one_ne_zero
      · exact e' _ α
  · obtain ⟨k, y, s, rfl⟩ | e := dSlots_cases (N := N) s
    · simp only [dSlots_mk, sum_cons2, Fin.prod_univ_succ]
      refine Eq.symm ((h.tr (σ := id) (M := fun _ => Ex X x) (Q := Ex X x) Function.injective_id (h.rot x k y (α 1) t) s
        (fun r => α r.succ.succ) (α 0)).trans ?_)
      rfl
    · simp only [e, mul_zero, Finset.sum_const_zero]
  · have key : {s : Fin (l + 2) → Ix ⊕ Pt ℤ | s r₀ = s₀ ∧ ∃ α : Fin (l + 2) → LieIdx N, tT (fun t =>
        dSlots (fun k φ (is : Fin l → Ix × LieIdx N) => vDl v (List.ofFn is) k φ t) fun r => (s r, α r)) ≠ 0} ⊆
        (fun q : Ix × Pt ℤ => mkS q.1 q.2 fun _ : Fin l => q.1) '' {q | q.1 ∈ supp q.2 ∧ mkS q.1 q.2 (fun _ : Fin l => q.1) r₀ = s₀} := by
      rintro s ⟨hs, α, hα⟩
      obtain ⟨k, x, s, rfl⟩ | e := dSlots_cases (N := N) s
      · simp only [dSlots_mk] at hα
        have h1 : k ∈ supp x := by
          by_contra q
          exact hα ((tT_congr (g := fun _ => 0) (Eventually.of_forall fun t => h.off_supp _ _ _ t q)).trans tT_zero)
        have h2 : s = fun _ => k := by
          by_contra q
          obtain ⟨r, hr⟩ := Function.ne_iff.1 q
          exact hα ((tT_congr (g := fun _ => 0) (Eventually.of_forall fun t => h.off_link s _ _ _ t hr)).trans tT_zero)
        subst h2
        exact ⟨(k, x), ⟨h1, hs⟩, rfl⟩
      · simp only [e, tT_zero, ne_eq, not_true_eq_false] at hα
    refine Set.Finite.subset (Set.Finite.image _ ?_) key
    cases s₀ with
    | inl k₀ =>
      refine ((Set.finite_singleton k₀).prod (h.fin k₀)).subset fun q hq => ?_
      have hk : q.1 = k₀ := by
        have h2 := hq.2
        revert h2
        refine Fin.cases (fun h2 => Sum.inl_injective h2) (fun r => ?_) r₀
        exact Fin.cases (fun h2 => by cases h2) (fun r h2 => Sum.inl_injective h2) r
      exact ⟨hk, by have := hq.1; rwa [hk] at this⟩
    | inr x₀ =>
      refine ((supp x₀).finite_toSet.prod (Set.finite_singleton x₀)).subset fun q hq => ?_
      have hk : q.2 = x₀ := by
        have h2 := hq.2
        revert h2
        refine Fin.cases (fun h2 => by cases h2) (fun r => ?_) r₀
        exact Fin.cases (fun h2 => Sum.inr_injective h2) (fun r h2 => by cases h2) r
      exact ⟨by have := hq.1; rwa [hk] at this, hk⟩

/-! ## One lattice -/

section One

variable (X : Lie N)

/-- `𝒟(A)φ` at the link `k` as a function of `A_k`, with the explicit neighbourhood of `0`. -/
theorem transDA_good (t : ℝ) (k : Link ℤ) (φ : GLab N) (A : Field ℤ (Lie N))
    (hY : YMFlow.Lib.Taylor.GoodA (matActLin (Upsilon X t (ptR k.1) (midpt k)) (A k))) :
    transDA X t A (Pi.single φ.1 (lieBasis N φ.2)) k = vL X k φ t (A k) := by
  rw [YMFlow.Lib.Taylor.transDA_eq_FY]
  refine congrArg (matAct _) ((congrArg (fun f => deriv f 0) (funext fun s => ?_)).trans
    (hY.hasDerivAt_log (gZ X t k φ.1 (lieBasis N φ.2))).deriv)
  show YMFlow.Lib.SUChart.skewL N (logSeries _) = _
  rw [MY_eq_cZ]; rfl

/-- `𝒟(A)φ` at a link is smooth in `(t, A_k)`. -/
theorem contDiffAt_vL (k : Link ℤ) (φ : GLab N) (n : ℕ) : ContDiffAt ℝ n (fun q : ℝ × Lie N => vL X k φ q.1 q.2) (0, 0) := by
  have h2 : ContDiffAt ℝ n (fun q : ℝ × Lie N => DYt X φ.1 (lieBasis N φ.2) k (q.1, matAct (Upsilon X q.1 (ptR k.1) (midpt k)) q.2))
      (0, 0) := by
    refine ContDiffAt.comp (g := DYt X φ.1 (lieBasis N φ.2) k)
      (f := fun q : ℝ × Lie N => (q.1, matAct (Upsilon X q.1 (ptR k.1) (midpt k)) q.2)) (0, 0) ?_
      (contDiffAt_fst.prodMk (contDiff_matAct_Upsilon X _ _).contDiffAt)
    show ContDiffAt ℝ n _ ((0 : ℝ), matAct _ (0 : Lie N))
    rw [YMFlow.Lib.Misc.matAct_zero]; exact contDiffAt_DYt X _ _ k n
  have h3 := (contDiff_matAct_Upsilon X (midpt k) (ptR k.1) (n := n)).contDiffAt.comp
    (x := ((0 : ℝ), (0 : Lie N))) (contDiffAt_fst.prodMk h2)
  refine h3.congr_of_eventuallyEq ?_
  have T : Tendsto (fun q : ℝ × Lie N => matAct (Upsilon X q.1 (ptR k.1) (midpt k)) q.2) (𝓝 (0, 0)) (𝓝 0) := by
    have := (contDiff_matAct_Upsilon X (ptR k.1) (midpt k) (n := 0)).continuous.tendsto ((0 : ℝ), (0 : Lie N))
    rwa [YMFlow.Lib.Misc.matAct_zero] at this
  filter_upwards [T.eventually YMFlow.Lib.Taylor.eventually_good] with q hq
  exact (transDA_good X q.1 k φ (fun _ => q.2) hq).symm.trans (transDA_eq_DYt X q.1 φ.1 (lieBasis N φ.2) (fun _ => q.2) k)

theorem adSU_magField_rot (t r : ℝ) (k : Link ℤ) (Z : Lie N) :
    adSU (magField X t k) (adSU (expSU (r • X)) Z) = adSU (expSU (r • X)) (adSU (magField X t k) Z) := by
  unfold magField
  split_ifs
  · simp only [YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.matAct_mul, (YMFlow.Lib.SUChart.commute_Ex X _ r).eq]
  · simp only [YMFlow.Lib.SUChart.adSU_one]

/-- `𝒟` at a link commutes with `exp(r ad_X)`. -/
theorem vL_rot (r : ℝ) (k : Link ℤ) (x : Pt ℤ) (β : LieIdx N) (t : ℝ) : ∀ᶠ Y in 𝓝 (0 : Lie N), vL X k (x, β) t Y =
    matActLin (Ex X r).transpose (∑ d, Ex X r d β • vL X k (x, d) t (matActLin (Ex X r) Y)) := by
  filter_upwards [(tendsto_matActL (Upsilon X t (ptR k.1) (midpt k))).eventually
    (ww_ad (expSU (r • X)) (gZ X t k x (lieBasis N β)))] with Y hY
  have e1 : matActLin (Upsilon X t (ptR k.1) (midpt k)) (matActLin (Ex X r) Y) =
      adSU (expSU (r • X)) (matActLin (Upsilon X t (ptR k.1) (midpt k)) Y) := by
    show matAct _ (matAct _ _) = adSU _ (matAct _ _)
    rw [YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.matAct_mul, ← YMFlow.Lib.SUChart.matAct_mul,
      YMFlow.Lib.SUChart.Upsilon_eq_Ex, (YMFlow.Lib.SUChart.commute_Ex X _ r).eq]
  have e2 : ∑ d, Ex X r d β • gZ X t k x (lieBasis N d) =
      (adSU (expSU (r • X)) (gZ X t k x (lieBasis N β)).1, adSU (expSU (r • X)) (gZ X t k x (lieBasis N β)).2) := by
    have s : ∀ y, (Pi.single x (matActLin (Ex X r) (lieBasis N β)) : Pt ℤ → Lie N) y =
        adSU (expSU (r • X)) ((Pi.single x (lieBasis N β) : Pt ℤ → Lie N) y) := fun y => by
      rw [YMFlow.Lib.SUChart.adSU_expSU_eq]
      simp only [Pi.single_apply]
      split_ifs
      · rfl
      · exact (map_zero (matActLin (Ex X r))).symm
    rw [gZ_sum, ← matActL_basis]
    unfold gZ
    rw [s, s, adSU_magField_rot]
  have e3 : ∑ d, Ex X r d β • vL X k (x, d) t (matActLin (Ex X r) Y) = matActLin (Upsilon X t (midpt k) (ptR k.1))
      (adSU (expSU (r • X)) (ww (gZ X t k x (lieBasis N β)) (matActLin (Upsilon X t (ptR k.1) (midpt k)) Y))) := by
    rw [← hY, ← e2, YMFlow.Lib.OneStep.ww_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, ← e1]; rfl
  rw [e3]
  show matAct _ _ = matAct _ (matAct _ (adSU _ _))
  rw [YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.matAct_mul, ← YMFlow.Lib.SUChart.matAct_mul,
    YMFlow.Lib.SUChart.Ex_transpose, YMFlow.Lib.SUChart.Upsilon_eq_Ex, ← YMFlow.Lib.SUChart.Ex_add, ← YMFlow.Lib.SUChart.Ex_add]
  congr 2
  ring

/-- The gauge vector fields of one lattice. -/
theorem gvf_one : GVF X linkSites ptSites YMFlow.Lib.Misc.sL (vL X) := by
  obtain ⟨H⟩ := YMFlow.Lib.SUChart.haarChart_nonempty N
  exact ⟨(gaugeV_one H X).off, YMFlow.Lib.Misc.finite_linksAt, (gaugeV_one H X).sm, contDiffAt_vL X, (gaugeC_one H X).cv, vL_rot X⟩

/-- **The derivatives of `𝒟` on one lattice** (`Dker`), every order. -/
theorem vok_DVert (l : ℕ) {dS : SiteData (Link ℤ ⊕ Pt ℤ)} (pl : ∀ k, dS.pos (.inl k) = linkSites.pos k)
    (pr : ∀ x, dS.pos (.inr x) = ptSites.pos x) (sl : ∀ u k, dS.shift u (.inl k) = .inl (linkSites.shift u k))
    (sr : ∀ u x, dS.shift u (.inr x) = .inr (ptSites.shift u x)) :
    VOk X dS fun (_ : Unit) (cfg : Fin (l + 2) → (Link ℤ ⊕ Pt ℤ) × LieIdx N) =>
      dSlots (fun k φ (is : Fin l → FLab N) => T3.mk ((Dker X is).entFG k φ)) cfg := by
  have e : (fun (_ : Unit) (cfg : Fin (l + 2) → (Link ℤ ⊕ Pt ℤ) × LieIdx N) =>
      dSlots (fun k φ (is : Fin l → FLab N) => T3.mk ((Dker X is).entFG k φ)) cfg) = fun _ cfg =>
        tT fun t => dSlots (fun k φ (is : Fin l → FLab N) => vDl (vL X) (List.ofFn is) k φ t) cfg := by
    funext _ cfg
    obtain ⟨k, x, s, q⟩ | q := dSlots_cases (N := N) (l := l) fun r => (cfg r).1
    · have : cfg = fun r => (mkS k x s r, (cfg r).2) := by rw [← q]
      rw [this]
      simp only [dSlots_mk, dV_one]
    · have h1 : ∀ t, dSlots (fun k φ (is : Fin l → FLab N) => vDl (vL X) (List.ofFn is) k φ t) cfg = 0 := fun t => q _ fun r => (cfg r).2
      simp only [h1, tT_zero]
      exact q _ fun r => (cfg r).2
  rw [e]
  exact (gvf_one X).vok sok_link pl pr sl sr l

end One

/-! ## The joint space -/

section Joint

variable {b : ℕ} (hb : 0 < b) (X : Lie N)

include hb

theorem cellOf_add_coarse (x u : Pt ℤ) : YMFlow.Lib.Misc.cellOf b (x + coarseZ b u) = YMFlow.Lib.Misc.cellOf b x + u := ediv_coarse hb x u

theorem coP_add (x u : Pt ℤ) : CoP b (x + coarseZ b u) ↔ CoP b x := by
  unfold CoP
  rw [cellOf_add_coarse hb, YMFlow.Lib.Misc.coarseZ_add]
  exact add_left_inj _

/-- The gauge vector fields of the joint space. -/
theorem gvf_joint : GVF X (jointLinkSites b) (finePtSites b) (sJ b) (vJ b X) where
  off k φ t hk := by
    cases k with
    | inl k => exact (gvf_one (fineX b X)).off k φ t fun q => hk (Finset.inl_mem_disjSum.2 q)
    | inr k =>
      show (if CoP b φ.1 then _ else _) = _
      split_ifs with h
      · refine (gvf_one X).off k (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) t fun q => hk (Finset.inr_mem_disjSum.2 ?_)
        rw [if_pos h]; exact q
      · rfl
  fin k := by
    cases k with
    | inl k => exact (YMFlow.Lib.Misc.finite_linksAt k).subset fun x hx => Finset.inl_mem_disjSum.1 hx
    | inr k =>
      refine ((YMFlow.Lib.Misc.finite_linksAt k).image (coarseZ b)).subset fun x hx => ?_
      have h := Finset.inr_mem_disjSum.1 hx
      by_cases q : CoP b x
      · rw [if_pos q] at h; exact ⟨YMFlow.Lib.Misc.cellOf b x, h, q⟩
      · rw [if_neg q] at h; simp at h
  sm k φ t n := by
    cases k with
    | inl k => exact (gvf_one (fineX b X)).sm k φ t n
    | inr k =>
      show ContDiffAt ℝ n (if CoP b φ.1 then _ else _) 0
      split_ifs
      · exact (gvf_one X).sm k _ t n
      · exact contDiffAt_const
  sm0 k φ n := by
    cases k with
    | inl k => exact (gvf_one (fineX b X)).sm0 k φ n
    | inr k =>
      by_cases h : CoP b φ.1
      · simp only [vJ, if_pos h]; exact (gvf_one X).sm0 k _ n
      · simp only [vJ, if_neg h]; exact contDiffAt_const
  cv u k x β t := by
    cases k with
    | inl k =>
      filter_upwards [(gvf_one (fineX b X)).cv (coarseZ b u) k x β t] with Y hY
      simp only [phT_fine hb] at hY
      exact hY
    | inr k =>
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      by_cases h : CoP b x
      · have h2 := (coP_add hb x u).2 h
        filter_upwards [(gvf_one X).cv u k (YMFlow.Lib.Misc.cellOf b x) β t] with Y hY
        have e : (b : ℝ)⁻¹ • ptR x = ptR (YMFlow.Lib.Misc.cellOf b x) := by
          conv_lhs => rw [← h]
          rw [YMFlow.Lib.Misc.ptR_coarseZ, smul_smul, inv_mul_cancel₀ hb', one_smul]
        show (if CoP b (x + coarseZ b u) then vL X (YMFlow.Lib.Misc.tl u k) (YMFlow.Lib.Misc.cellOf b (x + coarseZ b u), β) t
          else fun _ => 0) Y = _
        rw [if_pos h2, cellOf_add_coarse hb]
        refine hY.trans (congrArg _ (Finset.sum_congr rfl fun d _ => ?_))
        show phT X t u (ptR (YMFlow.Lib.Misc.cellOf b x)) d β • _ = phT X t u ((b : ℝ)⁻¹ • ptR x) d β •
          (if CoP b x then vL X k (YMFlow.Lib.Misc.cellOf b x, d) t else fun _ => 0) _
        rw [if_pos h, e]
        rfl
      · have h2 : ¬CoP b (x + coarseZ b u) := fun q => h ((coP_add hb x u).1 q)
        refine Eventually.of_forall fun Y => ?_
        show (if CoP b (x + coarseZ b u) then vL X (YMFlow.Lib.Misc.tl u k) (YMFlow.Lib.Misc.cellOf b (x + coarseZ b u), β) t
          else fun _ => 0) Y = matActLin _ (∑ d, _ • (if CoP b x then vL X k (YMFlow.Lib.Misc.cellOf b x, d) t else fun _ => 0) _)
        simp only [if_neg h, if_neg h2, smul_zero, Finset.sum_const_zero, map_zero]
  rot r k x β t := by
    cases k with
    | inl k =>
      have h := (gvf_one (fineX b X)).rot ((b : ℝ) ^ 2 * r) k x β t
      simp only [Ex_fineX hb] at h
      exact h
    | inr k =>
      by_cases h : CoP b x
      · simp only [vJ, if_pos h]; exact (gvf_one X).rot r k _ β t
      · simp only [vJ, if_neg h, smul_zero, Finset.sum_const_zero, map_zero]
        exact Eventually.of_forall fun _ => trivial

/-- A constant on one fine point, at the coarse points. -/
theorem single_coarse (x : Pt ℤ) (Z : Lie N) : (fun y => (Pi.single x Z : Pt ℤ → Lie N) (coarseZ b y)) =
    if CoP b x then Pi.single (YMFlow.Lib.Misc.cellOf b x) Z else 0 := by
  funext y
  split_ifs with h
  · by_cases e : y = YMFlow.Lib.Misc.cellOf b x
    · subst e; unfold CoP at h; rw [h, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne fun q => e (by rw [← q, dvZ_coarse hb])]
  · exact Pi.single_eq_of_ne (fun q : coarseZ b y = x => h (q ▸ coP_coarse hb y)) _

/-- `𝒟` on the joint space is `vJ` near `0`. -/
theorem eventually_jointDA (t : ℝ) (k : JLink) (φ : GLab N) : ∀ᶠ Y in 𝓝 (0 : Lie N),
    ∀ A : JLink → Lie N, A k = Y → jointDA b X t A (Pi.single φ.1 (lieBasis N φ.2)) k = vJ b X k φ t Y := by
  cases k with
  | inl k => exact (eventually_transDA (fineX b X) t k φ).mono fun Y hY A hA => hY (jFine A) hA
  | inr k =>
    refine (eventually_transDA X t k (YMFlow.Lib.Misc.cellOf b φ.1, φ.2)).mono fun Y hY A hA => ?_
    show transDA X t (jCoarse A) (fun y => (Pi.single φ.1 (lieBasis N φ.2) : Pt ℤ → Lie N) (coarseZ b y)) k =
      (if CoP b φ.1 then vL X k (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) t else fun _ => 0) Y
    rw [single_coarse hb]
    split_ifs
    · exact hY (jCoarse A) hA
    · have hx : ∃ x, k ∉ YMFlow.Lib.Misc.sL x := by
        by_contra q
        push Not at q
        exact Set.infinite_univ ((YMFlow.Lib.Misc.finite_linksAt k).subset fun x _ => q x)
      obtain ⟨x, hx⟩ := hx
      rw [show (0 : Pt ℤ → Lie N) = Pi.single x 0 from (Pi.single_zero x).symm]
      exact YMFlow.Lib.Taylor.transDA_off X t 0 _ hx

/-- The derivatives of `𝒟` on the joint space as the derivatives of `vJ`. -/
theorem tT_jointDker {m : ℕ} (is : Fin m → JLab N) (k : JLab N) (φ : GLab N) :
    T3.mk (fun n => jointDker b X is n k.1 φ.1 k.2 φ.2) = tT (vDl (vJ b X) (List.ofFn is) k φ) := by
  refine T3.ext fun n => ?_
  rw [tT_apply]
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  rw [labDeriv_eq]
  exact dD_congr (sliceNhd_coord k.1 (eventually_jointDA hb X t k.1 φ)) (fun A hA => by rw [hA A rfl]) _

omit hb in
/-- **`𝒟, 𝒟_i, 𝒟_{ij}, …` on the joint space as functions of the slots**: the slot `0` is the joint link of the value, the slot `1`
the fine point of the gauge parameter, the slots `2, 3, …` the joint links of the derivatives. -/
def jointDVert (b : ℕ) (X : Lie N) {l : ℕ} (cfg : Fin (l + 2) → JSlot N) : Fin 3 → ℝ :=
  dSlots (fun k φ (is : Fin l → JLab N) n => jointDker b X is n k.1 φ.1 k.2 φ.2) cfg

omit hb in
theorem jointDVert_cons {l : ℕ} (e : JLink) (x : Pt ℤ) (α β : LieIdx N) (is : Fin l → JLab N) (n : Fin 3) :
    jointDVert b X (Fin.cons (.inl e, α) (Fin.cons (.inr x, β) fun r => (.inl (is r).1, (is r).2))) n = jointDker b X is n e x α β :=
  congrFun (dSlots_cons (fun k φ (is : Fin l → JLab N) n => jointDker b X is n k.1 φ.1 k.2 φ.2) (e, α) (x, β) is) n

/-- **The derivatives of `𝒟` on the joint space** (`jointDker`), every order. -/
theorem vok_jointDVert (l : ℕ) : VOk X (jointSiteSites b)
    fun (_ : Unit) (cfg : Fin (l + 2) → JSlot N) => T3.mk (jointDVert b X cfg) := by
  have e : (fun (_ : Unit) (cfg : Fin (l + 2) → JSlot N) => T3.mk (jointDVert b X cfg)) = fun _ cfg =>
        tT fun t => dSlots (fun k φ (is : Fin l → JLab N) => vDl (vJ b X) (List.ofFn is) k φ t) cfg := by
    funext _ cfg
    unfold jointDVert
    obtain ⟨k, x, s, q⟩ | q := dSlots_cases (N := N) (l := l) fun r => (cfg r).1
    · have : cfg = fun r => (mkS k x s r, (cfg r).2) := by rw [← q]
      rw [this]
      simp only [dSlots_mk]
      exact tT_jointDker hb X _ (k, _) (x, _)
    · have h1 : ∀ t, dSlots (fun k φ (is : Fin l → JLab N) => vDl (vJ b X) (List.ofFn is) k φ t) cfg = 0 := fun t => q _ fun r => (cfg r).2
      have h2 : dSlots (fun k φ (is : Fin l → JLab N) n => jointDker b X is n k.1 φ.1 k.2 φ.2) cfg = (0 : Fin 3 → ℝ) :=
        q _ fun r => (cfg r).2
      simp only [h1, h2, tT_zero]
      rfl
  rw [e]
  exact (gvf_joint hb X).vok (sok_jointLink hb) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) l

end Joint

end YMFlow.Lib.Ward
