module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# x.retained, stage D4: the derivatives of a critical value

`Ψ` on `Y`, `w(B) = j(u(B)) + ιB` with `DΨ(w(B))[j e] = 0` near `B = 0`, `g = Ψ ∘ w`. With `y_b = Dw(0)b` and `z_{bb'} = D²w(0)[b,b']`:
`y_b` is on shell (`s1`), `z` solves the second-order equation (`s2`), `D³g = D³Ψ[y,y,y]` (`g3`) and
`D⁴g = D⁴Ψ[y,y,y,y] + Σ D³Ψ[z,y,y]` (`g4`): the third derivative of `u` does not enter.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Retained

namespace Cr

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The second derivative. -/
def D2 (F : X → Z) (x u v : X) : Z := fderiv ℝ (fderiv ℝ F) x u v

/-- The third derivative. -/
def D3 (F : X → Z) (x u v w : X) : Z := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u v w

/-- The fourth derivative. -/
def D4 (F : X → Z) (x u v w t : X) : Z := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ F))) x u v w t

theorem sm_fd {F : X → Z} {x : X} {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) F x) : ContDiffAt ℝ n (fderiv ℝ F) x :=
  h.fderiv_right (by exact_mod_cast le_rfl)

theorem sm_df {F : X → Z} {x : X} {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) F x) : DifferentiableAt ℝ F x :=
  h.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)

theorem sm_le {F : X → Z} {x : X} {m n : ℕ} (h : ContDiffAt ℝ n F x) (hm : m ≤ n) : ContDiffAt ℝ m F x := h.of_le (by exact_mod_cast hm)

theorem D2_symm {F : X → ℝ} {x : X} (h : ContDiffAt ℝ (2 : ℕ) F x) (u v : X) : D2 F x u v = D2 F x v u :=
  (h.isSymmSndFDerivAt (by simp)) u v

section Chain

variable {F : Y → Z} {w z y : X → Y} {x b : X}

/-- The chain rule. -/
theorem dd0 (hF : DifferentiableAt ℝ F (w x)) (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun x => F (w x)) x b = fderiv ℝ F (w x) (fderiv ℝ w x b) := by
  have h : HasFDerivAt (fun x => F (w x)) ((fderiv ℝ F (w x)).comp (fderiv ℝ w x)) x := hF.hasFDerivAt.comp x hw.hasFDerivAt
  rw [h.fderiv]; rfl

theorem dd1 (hF : DifferentiableAt ℝ (fderiv ℝ F) (w x)) (hw : DifferentiableAt ℝ w x) (hz : DifferentiableAt ℝ z x) :
    fderiv ℝ (fun x => fderiv ℝ F (w x) (z x)) x b = D2 F (w x) (fderiv ℝ w x b) (z x) + fderiv ℝ F (w x) (fderiv ℝ z x b) := by
  have h0 : HasFDerivAt (fun x => fderiv ℝ F (w x)) ((fderiv ℝ (fderiv ℝ F) (w x)).comp (fderiv ℝ w x)) x :=
    hF.hasFDerivAt.comp x hw.hasFDerivAt
  rw [(h0.clm_apply hz.hasFDerivAt).fderiv]
  simp [D2, add_comm]

theorem dd2 (hF : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) (w x)) (hw : DifferentiableAt ℝ w x) (hz : DifferentiableAt ℝ z x)
    (hy : DifferentiableAt ℝ y x) :
    fderiv ℝ (fun x => D2 F (w x) (z x) (y x)) x b = D3 F (w x) (fderiv ℝ w x b) (z x) (y x) + D2 F (w x) (fderiv ℝ z x b) (y x) +
      D2 F (w x) (z x) (fderiv ℝ y x b) := by
  have h0 : HasFDerivAt (fun x => fderiv ℝ (fderiv ℝ F) (w x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (w x)).comp (fderiv ℝ w x)) x :=
    HasFDerivAt.comp (g := fderiv ℝ (fderiv ℝ F)) (f := w) x hF.hasFDerivAt hw.hasFDerivAt
  have h1 := h0.clm_apply hz.hasFDerivAt
  have h2 := h1.clm_apply hy.hasFDerivAt
  have e : fderiv ℝ (fun x => D2 F (w x) (z x) (y x)) x = _ := h2.fderiv
  rw [e]
  simp [D2, D3]
  abel

end Chain

section Last

variable {F : X → Z} {x : X} {v : X}

/-- The derivatives of `DF[v]`. -/
theorem L1 (h : ContDiffAt ℝ (2 : ℕ) F x) (u : X) : fderiv ℝ (fun x => fderiv ℝ F x v) x u = D2 F x u v := by
  have h1 := ((sm_df (n := 0) (sm_fd h)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
  rw [h1]; simp [D2]

theorem L1' (h : ContDiffAt ℝ (3 : ℕ) F x) (u t : X) : fderiv ℝ (fun x => D2 F x t v) x u = D3 F x u t v := by
  have h1 := (((sm_df (n := 0) (sm_fd (sm_fd h))).hasFDerivAt.clm_apply (hasFDerivAt_const t x)).clm_apply (hasFDerivAt_const v x)).fderiv
  have e : fderiv ℝ (fun x => D2 F x t v) x = _ := h1
  rw [e]; simp [D3]

theorem L1'' (h : ContDiffAt ℝ (4 : ℕ) F x) (u t s : X) : fderiv ℝ (fun x => D3 F x t s v) x u = D4 F x u t s v := by
  have h1 := ((((sm_df (n := 0) (sm_fd (sm_fd (sm_fd h)))).hasFDerivAt.clm_apply (hasFDerivAt_const t x)).clm_apply
    (hasFDerivAt_const s x)).clm_apply (hasFDerivAt_const v x)).fderiv
  have e : fderiv ℝ (fun x => D3 F x t s v) x = _ := h1
  rw [e]; simp [D4]

theorem smL {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) F x) : ContDiffAt ℝ n (fun x => fderiv ℝ F x v) x := (sm_fd h).clm_apply contDiffAt_const

theorem L2 (h : ContDiffAt ℝ (3 : ℕ) F x) (u t : X) : D2 (fun x => fderiv ℝ F x v) x u t = D3 F x u t v := by
  rw [← L1 (smL h), ← L1' h]
  have q : ∀ᶠ x' in 𝓝 x, ContDiffAt ℝ (3 : ℕ) F x' := h.eventually (by simp)
  have e : (fun x => fderiv ℝ (fun x => fderiv ℝ F x v) x t) =ᶠ[𝓝 x] fun x => D2 F x t v :=
    q.mono fun x' h' => L1 (sm_le h' (by norm_num)) t
  rw [e.fderiv_eq]

theorem L3 (h : ContDiffAt ℝ (4 : ℕ) F x) (u t s : X) : D3 (fun x => fderiv ℝ F x v) x u t s = D4 F x u t s v := by
  rw [← L1' (smL h), ← L1'' h]
  have q : ∀ᶠ x' in 𝓝 x, ContDiffAt ℝ (4 : ℕ) F x' := h.eventually (by simp)
  have e : (fun x => D2 (fun x => fderiv ℝ F x v) x t s) =ᶠ[𝓝 x] fun x => D3 F x t s v :=
    q.mono fun x' h' => L2 (sm_le h' (by norm_num)) t s
  rw [e.fderiv_eq]

theorem D2_congr {F' : X → Z} (h : F =ᶠ[𝓝 x] F') (u t : X) : D2 F x u t = D2 F' x u t := by
  unfold D2; rw [h.fderiv.fderiv_eq]

theorem D3_congr {F' : X → Z} (h : F =ᶠ[𝓝 x] F') (u t s : X) : D3 F x u t s = D3 F' x u t s := by
  unfold D3; rw [h.fderiv.fderiv.fderiv_eq]

end Last

section Comp

variable {G : Y → Z} {w : X → Y} {x : X}

theorem comp1 (hG : ContDiffAt ℝ (1 : ℕ) G (w x)) (hw : ContDiffAt ℝ (1 : ℕ) w x) (b : X) :
    fderiv ℝ (fun x => G (w x)) x b = fderiv ℝ G (w x) (fderiv ℝ w x b) := dd0 (sm_df (n := 0) hG) (sm_df (n := 0) hw)

/-- The second derivative of a composition. -/
theorem comp2 (hG : ContDiffAt ℝ (2 : ℕ) G (w x)) (hw : ContDiffAt ℝ (2 : ℕ) w x) (b c : X) :
    D2 (fun x => G (w x)) x b c = D2 G (w x) (fderiv ℝ w x b) (fderiv ℝ w x c) + fderiv ℝ G (w x) (D2 w x b c) := by
  have e : (fun x => fderiv ℝ (fun x => G (w x)) x c) =ᶠ[𝓝 x] fun x => fderiv ℝ G (w x) (fderiv ℝ w x c) := by
    filter_upwards [hw.continuousAt.eventually (hG.eventually (by simp)), hw.eventually (by simp)] with x' h1 h2
    exact comp1 (sm_le h1 (by norm_num)) (sm_le h2 (by norm_num)) c
  have hGw : ContDiffAt ℝ (2 : ℕ) (fun x => G (w x)) x := ContDiffAt.comp (g := G) (f := w) x hG hw
  rw [← L1 hGw, e.fderiv_eq, dd1 (sm_df (n := 0) (sm_fd hG)) (sm_df (n := 1) hw) (sm_df (n := 0) (smL hw)), L1 hw]

/-- The third derivative of a composition. -/
theorem comp3 (hG : ContDiffAt ℝ (3 : ℕ) G (w x)) (hw : ContDiffAt ℝ (3 : ℕ) w x) (b c d : X) :
    D3 (fun x => G (w x)) x b c d = D3 G (w x) (fderiv ℝ w x b) (fderiv ℝ w x c) (fderiv ℝ w x d) +
      D2 G (w x) (D2 w x b c) (fderiv ℝ w x d) + D2 G (w x) (fderiv ℝ w x c) (D2 w x b d) + D2 G (w x) (fderiv ℝ w x b) (D2 w x c d) +
      fderiv ℝ G (w x) (D3 w x b c d) := by
  have e : (fun x => D2 (fun x => G (w x)) x c d) =ᶠ[𝓝 x] fun x => D2 G (w x) (fderiv ℝ w x c) (fderiv ℝ w x d) + fderiv ℝ G (w x) (D2 w x c d) := by
    filter_upwards [hw.continuousAt.eventually (hG.eventually (by simp)), hw.eventually (by simp)] with x' h1 h2
    exact comp2 (sm_le h1 (by norm_num)) (sm_le h2 (by norm_num)) c d
  have hw1 : ∀ c, DifferentiableAt ℝ (fun x => fderiv ℝ w x c) x := fun c => sm_df (n := 1) (smL hw)
  have hw2 : DifferentiableAt ℝ (fun x => D2 w x c d) x := ((sm_df (n := 0) (sm_fd (sm_fd hw))).clm_apply (differentiableAt_const c)).clm_apply
    (differentiableAt_const d)
  have hG1 := sm_df (n := 1) (sm_fd hG)
  have hG2 := sm_df (n := 0) (sm_fd (sm_fd hG))
  have hwd := sm_df (n := 2) hw
  have k1 : DifferentiableAt ℝ (fun x => D2 G (w x) (fderiv ℝ w x c) (fderiv ℝ w x d)) x :=
    ((hG2.comp x hwd).clm_apply (hw1 c)).clm_apply (hw1 d)
  have k2 : DifferentiableAt ℝ (fun x => fderiv ℝ G (w x) (D2 w x c d)) x := (hG1.comp x hwd).clm_apply hw2
  have h2 : ContDiffAt ℝ (2 : ℕ) w x := sm_le hw (by norm_num)
  have hGw : ContDiffAt ℝ (3 : ℕ) (fun x => G (w x)) x := ContDiffAt.comp (g := G) (f := w) x hG hw
  rw [← L1' hGw, e.fderiv_eq, fderiv_fun_add k1 k2, add_apply, dd2 hG2 hwd (hw1 c) (hw1 d), dd1 hG1 hwd hw2, L1 h2, L1 h2, L1' hw]
  abel

end Comp

/-! ## The critical value -/

section Crit

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : Y → ℝ} {u : P → E}
  {j : E →L[ℝ] Y} {ι : P →L[ℝ] Y}

/-- A critical family. -/
structure Fam (Ψ : Y → ℝ) (u : P → E) (j : E →L[ℝ] Y) (ι : P →L[ℝ] Y) : Prop where
  hΨ : ContDiffAt ℝ (5 : ℕ) Ψ (j (u 0) + ι 0)
  hu : ContDiffAt ℝ (4 : ℕ) u 0
  hc : ∀ᶠ B in 𝓝 (0 : P), ∀ e, fderiv ℝ Ψ (j (u B) + ι B) (j e) = 0

/-- The first-order vector. -/
def yv (u : P → E) (j : E →L[ℝ] Y) (ι : P →L[ℝ] Y) (b : P) : Y := j (fderiv ℝ u 0 b) + ι b

/-- The second-order vector. -/
def zv (u : P → E) (j : E →L[ℝ] Y) (b c : P) : Y := j (D2 u 0 b c)

variable (h : Fam Ψ u j ι)

include h

theorem Fam.sw : ContDiffAt ℝ (4 : ℕ) (fun B => j (u B) + ι B) 0 := (j.contDiff.contDiffAt.comp 0 h.hu).add ι.contDiff.contDiffAt

theorem Fam.w1 : ∀ᶠ B in 𝓝 (0 : P), ∀ b, fderiv ℝ (fun B => j (u B) + ι B) B b = j (fderiv ℝ u B b) + ι b := by
  filter_upwards [h.hu.eventually (by simp)] with B hB b
  have hd := (sm_df (n := 3) hB).hasFDerivAt
  have e : HasFDerivAt (fun B => j (u B) + ι B) (j.comp (fderiv ℝ u B) + ι) B := (j.hasFDerivAt.comp B hd).add ι.hasFDerivAt
  rw [e.fderiv]; rfl

theorem Fam.w2 : ∀ᶠ B in 𝓝 (0 : P), ∀ b c, D2 (fun B => j (u B) + ι B) B b c = j (D2 u B b c) := by
  filter_upwards [h.hu.eventually (by simp), h.sw.eventually (by simp), h.w1.eventually_nhds] with B hB hw h1 b c
  rw [← L1 (sm_le hw (by norm_num)), ← L1 (sm_le hB (by norm_num))]
  have e : (fun B => fderiv ℝ (fun B => j (u B) + ι B) B c) =ᶠ[𝓝 B] fun B => j (fderiv ℝ u B c) + ι c := h1.mono fun B' h' => h' c
  have hd : DifferentiableAt ℝ (fun B => fderiv ℝ u B c) B := sm_df (n := 2) (smL hB)
  have k : HasFDerivAt (fun B => j (fderiv ℝ u B c) + ι c) (j.comp (fderiv ℝ (fun B => fderiv ℝ u B c) B)) B :=
    (j.hasFDerivAt.comp B hd.hasFDerivAt).add_const _
  rw [e.fderiv_eq, k.fderiv]; rfl

theorem Fam.w3 (b c d : P) : D3 (fun B => j (u B) + ι B) 0 b c d = j (D3 u 0 b c d) := by
  rw [← L1' (sm_le h.sw (by norm_num)), ← L1' (sm_le h.hu (by norm_num))]
  have e : (fun B => D2 (fun B => j (u B) + ι B) B c d) =ᶠ[𝓝 0] fun B => j (D2 u B c d) := h.w2.mono fun B' h' => h' c d
  have hd : DifferentiableAt ℝ (fun B => D2 u B c d) 0 :=
    ((sm_df (n := 1) (sm_fd (sm_fd h.hu))).clm_apply (differentiableAt_const c)).clm_apply (differentiableAt_const d)
  have k : HasFDerivAt (fun B => j (D2 u B c d)) (j.comp (fderiv ℝ (fun B => D2 u B c d) 0)) 0 := j.hasFDerivAt.comp 0 hd.hasFDerivAt
  rw [e.fderiv_eq, k.fderiv]; rfl

theorem Fam.y_eq (b : P) : fderiv ℝ (fun B => j (u B) + ι B) 0 b = yv u j ι b := h.w1.self_of_nhds b

theorem Fam.z_eq (b c : P) : D2 (fun B => j (u B) + ι B) 0 b c = zv u j b c := h.w2.self_of_nhds b c

/-- `y_b` is on shell. -/
theorem Fam.s1 (b : P) (e : E) : D2 Ψ (j (u 0) + ι 0) (yv u j ι b) (j e) = 0 := by
  have k : (fun B => fderiv ℝ Ψ (j (u B) + ι B) (j e)) =ᶠ[𝓝 0] fun _ => 0 := h.hc.mono fun B hB => hB e
  have q := comp1 (G := fun y => fderiv ℝ Ψ y (j e)) (w := fun B => j (u B) + ι B) (sm_le (smL (n := 4) h.hΨ) (by norm_num))
    (sm_le h.sw (by norm_num)) b
  rw [k.fderiv_eq, L1 (sm_le h.hΨ (by norm_num)), h.y_eq] at q
  simpa using q.symm

/-- `z` solves the second-order equation. -/
theorem Fam.s2 (b c : P) (e : E) : D3 Ψ (j (u 0) + ι 0) (yv u j ι b) (yv u j ι c) (j e) + D2 Ψ (j (u 0) + ι 0) (zv u j b c) (j e) = 0 := by
  have k : (fun B => fderiv ℝ Ψ (j (u B) + ι B) (j e)) =ᶠ[𝓝 0] fun _ => 0 := h.hc.mono fun B hB => hB e
  have q := comp2 (G := fun y => fderiv ℝ Ψ y (j e)) (w := fun B => j (u B) + ι B) (sm_le (smL (n := 4) h.hΨ) (by norm_num))
    (sm_le h.sw (by norm_num)) b c
  rw [D2_congr k, L1 (sm_le h.hΨ (by norm_num)), L2 (sm_le h.hΨ (by norm_num)), h.y_eq, h.y_eq, h.z_eq] at q
  rw [← q]; simp [D2]

/-- The first derivative of the critical value, as a function. -/
theorem Fam.g1 (b : P) : (fun B => fderiv ℝ (fun B => Ψ (j (u B) + ι B)) B b) =ᶠ[𝓝 0] fun B => fderiv ℝ Ψ (j (u B) + ι B) (yv u j ι b) := by
  filter_upwards [h.sw.continuousAt.eventually (h.hΨ.eventually (by simp)), h.sw.eventually (by simp), h.w1, h.hc] with B h1 h2 h3 h4
  rw [comp1 (G := Ψ) (w := fun B => j (u B) + ι B) (sm_le h1 (by norm_num)) (sm_le h2 (by norm_num)), h3, yv, map_add, map_add, h4, h4]

theorem Fam.sz (b : P) (e : E) : D2 Ψ (j (u 0) + ι 0) (j e) (yv u j ι b) = 0 := by
  rw [D2_symm (sm_le h.hΨ (by norm_num))]; exact h.s1 b e

theorem Fam.sg : ContDiffAt ℝ (4 : ℕ) (fun B => Ψ (j (u B) + ι B)) 0 :=
  ContDiffAt.comp (g := Ψ) (f := fun B => j (u B) + ι B) 0 (sm_le h.hΨ (by norm_num)) h.sw

/-- **The third derivative of the critical value.** -/
theorem Fam.g3 (b c d : P) : D3 (fun B => Ψ (j (u B) + ι B)) 0 b c d = D3 Ψ (j (u 0) + ι 0) (yv u j ι b) (yv u j ι c) (yv u j ι d) := by
  have q := comp2 (G := fun y => fderiv ℝ Ψ y (yv u j ι d)) (w := fun B => j (u B) + ι B) (sm_le (smL (n := 4) h.hΨ) (by norm_num))
    (sm_le h.sw (by norm_num)) b c
  rw [← L2 (sm_le h.sg (by norm_num)), D2_congr (h.g1 d), q, L1 (sm_le h.hΨ (by norm_num)), L2 (sm_le h.hΨ (by norm_num)), h.y_eq, h.y_eq,
    h.z_eq, zv, h.sz, add_zero]

/-- **The fourth derivative of the critical value.** -/
theorem Fam.g4 (a b c d : P) : D4 (fun B => Ψ (j (u B) + ι B)) 0 a b c d =
    D4 Ψ (j (u 0) + ι 0) (yv u j ι a) (yv u j ι b) (yv u j ι c) (yv u j ι d) + D3 Ψ (j (u 0) + ι 0) (zv u j a b) (yv u j ι c) (yv u j ι d) +
      D3 Ψ (j (u 0) + ι 0) (yv u j ι b) (zv u j a c) (yv u j ι d) + D3 Ψ (j (u 0) + ι 0) (yv u j ι a) (zv u j b c) (yv u j ι d) := by
  have q := comp3 (G := fun y => fderiv ℝ Ψ y (yv u j ι d)) (w := fun B => j (u B) + ι B) (sm_le (smL (n := 4) h.hΨ) (by norm_num))
    (sm_le h.sw (by norm_num)) a b c
  have h2 := fun s t => L2 (F := Ψ) (v := yv u j ι d) (sm_le h.hΨ (by norm_num) : ContDiffAt ℝ (3 : ℕ) Ψ (j (u 0) + ι 0)) s t
  rw [← L3 h.sg, D3_congr (h.g1 d), q, L3 (sm_le h.hΨ (by norm_num)), h2, h2, h2, L1 (sm_le h.hΨ (by norm_num)), h.y_eq, h.y_eq, h.y_eq,
    h.z_eq, h.z_eq, h.z_eq, h.w3, h.sz, add_zero]

/-- **The first derivative of a function along the family.** -/
theorem Fam.f1 {M : Y → ℝ} (hM : ContDiffAt ℝ (2 : ℕ) M (j (u 0) + ι 0)) (b : P) :
    fderiv ℝ (fun B => M (j (u B) + ι B)) 0 b = fderiv ℝ M (j (u 0) + ι 0) (yv u j ι b) := by
  rw [← h.y_eq]; exact comp1 (w := fun B => j (u B) + ι B) (sm_le hM (by norm_num)) (sm_le h.sw (by norm_num)) b

/-- **The second derivative of a function along the family.** -/
theorem Fam.f2 {M : Y → ℝ} (hM : ContDiffAt ℝ (2 : ℕ) M (j (u 0) + ι 0)) (b c : P) : D2 (fun B => M (j (u B) + ι B)) 0 b c =
    D2 M (j (u 0) + ι 0) (yv u j ι b) (yv u j ι c) + fderiv ℝ M (j (u 0) + ι 0) (zv u j b c) := by
  rw [← h.y_eq, ← h.y_eq, ← h.z_eq]; exact comp2 (w := fun B => j (u B) + ι B) hM (sm_le h.sw (by norm_num)) b c

end Crit

end Cr

end YMFlow.M3.Proofs.Retained
