module

public import SigmaModel.Proofs.Bg.Forms.Codifferential.Restrict
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
import Mathlib.Tactic.Ring

/-!
# Source support and the pair equations for ScreenLocalTail
The weak equations of L5752–L5756 and the source support used at L5793.
-/

public section

open MeasureTheory ContinuousAlternatingMap
open scoped InnerProductSpace

namespace SigmaModel.ScreenLocalTail

open FormCalc Bg Bg.Codifferential

variable {ι : Type} [Fintype ι] {n : ℕ}

omit [Fintype ι] in
private theorem eq_at_singleton_index (I : Idx ι n 1) : I = fun _ => I 0 := by
  funext k
  rw [Subsingleton.elim k 0]

omit [Fintype ι] in
private theorem frame_eq_of_eq {q q' : Config ι n} (b : ι × Fin n) (h : q b.1 = q' b.1) :
    frame q b = frame q' b := by
  simp only [frame, ambFrame, ambient, h]

omit [Fintype ι] in
private theorem frame_mask (S : Set ι) [DecidablePred (· ∈ S)] (q : Config ι n) (b : ι × Fin n) :
    speedMap (fun x => if x ∈ S then 1 else 0) (frame q b) =
      if b.1 ∈ S then frame q b else 0 := by
  rw [speedMap_frame]
  split <;> simp

private noncomputable def freeze (S : Set ι) [DecidablePred (· ∈ S)] (q₀ : Config ι n)
    (u : ι → Amb n) : ι → Amb n :=
  speedMap (fun x => if x ∈ S then 1 else 0) u + fun x => if x ∈ S then 0 else (q₀ x : Amb n)

omit [Fintype ι] in
private theorem freeze_apply (S : Set ι) [DecidablePred (· ∈ S)] (q₀ : Config ι n)
    (u : ι → Amb n) (x : ι) : freeze S q₀ u x = if x ∈ S then u x else q₀ x := by
  by_cases hx : x ∈ S <;> simp [freeze, speedMap, hx]

private theorem freeze_frame (S : Set ι) [DecidablePred (· ∈ S)] (q₀ q : Config ι n)
    (b : ι × Fin n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (ι → Amb n) → E} (hF : Differentiable ℝ F) :
    fderiv ℝ (F ∘ freeze S q₀) (ambient q) (frame q b) =
      fderiv ℝ F (freeze S q₀ (ambient q)) (if b.1 ∈ S then frame q b else 0) := by
  let L := speedMap (n := n) (fun x => if x ∈ S then 1 else 0)
  have h := (hF (freeze S q₀ (ambient q))).hasFDerivAt.comp (ambient q)
    (L.hasFDerivAt.add_const (fun x => if x ∈ S then 0 else (q₀ x : Amb n)))
  rw [h.fderiv, ContinuousLinearMap.comp_apply, frame_mask]

private theorem frame_deriv_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : (ι → Amb n) → E} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (he : ∀ q : Config ι n, F (ambient q) = G (ambient q)) (q : Config ι n) (b : ι × Fin n) :
    fderiv ℝ F (ambient q) (frame q b) = fderiv ℝ G (ambient q) (frame q b) := by
  have h := fderiv_frame_eq_zero (f := F - G) (fun q => sub_eq_zero.mpr (he q)) q b
    ((hF _).sub (hG _))
  rwa [fderiv_sub (hF _) (hG _), _root_.sub_apply, sub_eq_zero] at h

private theorem frame_deriv_zero_of_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (ι → Amb n) → E} (hF : Differentiable ℝ F) (S : Set ι)
    (h : ∀ u v, Set.EqOn u v S → F u = F v) (q : Config ι n) (b : ι × Fin n)
    (hb : b.1 ∉ S) : fderiv ℝ F (ambient q) (frame q b) = 0 := by
  classical
  have he : F = F ∘ freeze S q := by
    funext u
    exact h _ _ fun x hx => by simp [freeze_apply, hx]
  calc
    _ = fderiv ℝ (F ∘ freeze S q) (ambient q) (frame q b) := congrArg
      (fun f => fderiv ℝ f (ambient q) (frame q b)) he
    _ = 0 := by rw [freeze_frame S q q b hF, ite_eq_right hb, _root_.map_zero]

private noncomputable def localOneForm (S : Set ι) [DecidablePred (· ∈ S)] (q₀ : Config ι n)
    (a : Smooth ℝ ι n 1) : Smooth ℝ ι n 1 where
  toFun := (compContinuousLinearMapCLM (speedMap (fun x => if x ∈ S then 1 else 0)) ∘
    a.toFun) ∘ freeze S q₀
  smooth := by
    unfold freeze
    let M := speedMap (n := n) (fun x => if x ∈ S then 1 else 0)
    exact ((compContinuousLinearMapCLM (F := ℝ) (ι := Fin 1) M).contDiff.comp a.smooth).comp
      (M.contDiff.add contDiff_const)

private theorem localOneForm_val (S : Set ι) [DecidablePred (· ∈ S)] (q₀ : Config ι n)
    (a : Smooth ℝ ι n 1) (ha : ∀ q I, (I 0).1 ∉ S → a.val q I = 0)
    (hl : ∀ q q', Set.EqOn q q' S → a.val q = a.val q') :
    (localOneForm S q₀ a).val = a.val := by
  funext q I
  let q' (x : ι) := if x ∈ S then q x else q₀ x
  have hq : ambient q' = freeze S q₀ (ambient q) := by
    funext x
    by_cases hx : x ∈ S <;> simp [q', ambient, freeze_apply, hx]
  simp only [Smooth.val, Smooth.coeff, localOneForm, Function.comp_apply,
    compContinuousLinearMapCLM_apply, compContinuousLinearMap_apply]
  by_cases hI : (I 0).1 ∈ S
  · have hframe (k : Fin 1) : speedMap (fun x => if x ∈ S then 1 else 0)
        (ambFrame (ambient q) (I k)) = frame q' (I k) := by
      rw [Subsingleton.elim k 0]
      rw [show ambFrame (ambient q) (I 0) = frame q (I 0) from rfl,
        frame_mask, ite_eq_left hI]
      exact frame_eq_of_eq (I 0) (by simp [q', hI])
    change a.toFun (freeze S q₀ (ambient q)) (fun k =>
      speedMap (fun x => if x ∈ S then 1 else 0) (ambFrame (ambient q) (I k))) = _
    simp_rw [hframe, ← hq]
    exact congrFun (hl q' q fun x hx => by simp [q', hx]) I
  · change (a.toFun (freeze S q₀ (ambient q))) _ = a.val q I
    rw [ha q I hI]
    apply (a.toFun _).toAlternatingMap.toMultilinearMap.map_coord_zero (i := 0)
    change speedMap (fun x => if x ∈ S then 1 else 0) (frame q (I 0)) = 0
    simpa only [ite_eq_right hI] using frame_mask S q (I 0)

private theorem localOneForm_ext (S : Set ι) [DecidablePred (· ∈ S)] (q₀ : Config ι n)
    (a : Smooth ℝ ι n 1) (w : ι → ℝ) (q : Config ι n) (J : Idx ι n 2)
    (hJ : ∃ k, (J k).1 ∉ S) :
    (localOneForm S q₀ a).ext w q J = 0 := by
  obtain ⟨k, hk⟩ := hJ
  let L := compContinuousLinearMapCLM (F := ℝ) (ι := Fin 1)
    (speedMap (n := n) (fun x => if x ∈ S then 1 else 0))
  have hdiff : Differentiable ℝ (L ∘ a.toFun) :=
    L.differentiable.comp (a.smooth.differentiable (by simp))
  unfold Smooth.ext
  apply Finset.sum_eq_zero
  intro l _
  have hf := freeze_frame S q₀ q (J l) hdiff
  change fderiv ℝ (localOneForm S q₀ a).toFun (ambient q) (frame q (J l)) = _ at hf
  rw [hf]
  by_cases hl : l = k
  · subst l
    simp [hk]
  · have he : l.succAbove 0 = k := by
      have hne := Fin.succAbove_ne l (0 : Fin 1)
      fin_cases l <;> fin_cases k <;> simp_all
    rw [show fderiv ℝ (L ∘ a.toFun) (freeze S q₀ (ambient q)) =
        L.comp (fderiv ℝ a.toFun (freeze S q₀ (ambient q))) from
      (L.hasFDerivAt.comp _ ((a.smooth.differentiable (by simp) _).hasFDerivAt)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, L, compContinuousLinearMapCLM_apply,
      compContinuousLinearMap_apply]
    have hz : (fderiv ℝ a.toFun (freeze S q₀ (ambient q))
        (if (J l).1 ∈ S then frame q (J l) else 0)).toAlternatingMap.toMultilinearMap
        (fun i => speedMap (fun x => if x ∈ S then 1 else 0) (frame q (J (l.succAbove i)))) =
          0 := by
      apply MultilinearMap.map_coord_zero (i := 0)
      rw [he, frame_mask, ite_eq_right hk]
    have hz' : (fderiv ℝ a.toFun (freeze S q₀ (ambient q))
        (if (J l).1 ∈ S then frame q (J l) else 0))
        (fun i => speedMap (fun x => if x ∈ S then 1 else 0) (frame q (J (l.succAbove i)))) =
          0 := hz
    rw [show _ ∘ (fun i => frame q (J (l.succAbove i))) = (fun i =>
      speedMap (fun x => if x ∈ S then 1 else 0) (frame q (J (l.succAbove i)))) from rfl,
      hz', mul_zero]

private theorem pair_smooth (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (pairPotential β c g) := by
  unfold pairPotential
  have h (x : ι) := contDiff_apply (𝕜 := ℝ) (Amb n) (n := ↑(⊤ : ℕ∞)) x
  exact (contDiff_const.mul (((ContDiff.sum fun x _ => ContDiff.sum fun y _ =>
    contDiff_const.mul ((h x).inner ℝ (h y))).div_const 2).add
      (ContDiff.sum fun x _ => contDiff_const.inner ℝ (h x)))).neg

private theorem pair_deriv (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (u v : ι → Amb n) :
    fderiv ℝ (pairPotential β c g) u v =
      -(β * ((∑ x, ∑ y, c x y * (⟪v x, u y⟫_ℝ + ⟪u x, v y⟫_ℝ)) / 2 +
        ∑ x, ⟪g x, v x⟫_ℝ)) := by
  let L (x : ι) (t : ℝ) := u x + t • v x
  have hL (x : ι) : HasDerivAt (L x) (v x) 0 := by
    simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const (v x)).const_add (u x)
  have hprod (x y : ι) : HasDerivAt (fun t => c x y * ⟪L x t, L y t⟫_ℝ)
      (c x y * (⟪v x, u y⟫_ℝ + ⟪u x, v y⟫_ℝ)) 0 := by
    simpa [L, add_comm] using ((hL x).inner ℝ (hL y)).const_mul (c x y)
  have hex (x : ι) : HasDerivAt (fun t => ⟪g x, L x t⟫_ℝ) ⟪g x, v x⟫_ℝ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (g x)).inner ℝ (hL x)
  have hp := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun y _ => hprod x y
  have hg := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hex x
  have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have he : u = u + (0 : ℝ) • v := by simp
  have hd : HasFDerivAt (pairPotential β c g) (fderiv ℝ (pairPotential β c g) u)
      (u + (0 : ℝ) • v) := he ▸ ((pair_smooth β c g).differentiable (by simp) u).hasFDerivAt
  have h' := (((hp.div_const 2).add hg).const_mul β).neg
  apply (hd.comp_hasDerivAt 0 hl).unique
  convert h' using 1
  rfl

private theorem pair_deriv_local (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (N : Set ι) {x : ι}
    (hx : ∀ y, c x y ≠ 0 → y ∈ N) (u v e : ι → Amb n) (he : ∀ z, z ≠ x → e z = 0)
    (huv : Set.EqOn u v N) :
    fderiv ℝ (pairPotential β c g) u e = fderiv ℝ (pairPotential β c g) v e := by
  rw [pair_deriv, pair_deriv]
  congr 4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : c i j = 0
  · simp [h]
  congr 1
  congr 1
  · by_cases hi : i = x
    · subst i
      rw [huv (hx j h)]
    · simp [he i hi]
  · by_cases hj : j = x
    · subst j
      rw [huv (hx i (by simpa only [← hc i x] using h))]
    · simp [he j hj]

private theorem fderiv_local {F : (ι → Amb n) → ℝ} (hF : Differentiable ℝ F) (S : Set ι)
    (h : ∀ u v, Set.EqOn u v S → F u = F v) {u v : ι → Amb n}
    (huv : Set.EqOn u v S) (e : ι → Amb n) :
    fderiv ℝ F u e = fderiv ℝ F v e := by
  have hl (r : ι → Amb n) : HasDerivAt (fun t : ℝ => r + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add r
  have hd (r : ι → Amb n) : HasDerivAt (fun t : ℝ => F (r + t • e)) (fderiv ℝ F r e) 0 := by
    have h0 : r = r + (0 : ℝ) • e := by simp
    exact (h0 ▸ (hF r).hasFDerivAt : HasFDerivAt F (fderiv ℝ F r) (r + (0 : ℝ) • e))
      |>.comp_hasDerivAt 0 (hl r)
  have he : (fun t : ℝ => F (u + t • e)) = fun t => F (v + t • e) := by
    funext t
    apply h
    intro x hx
    simp [huv hx]
  exact (he ▸ hd u).unique (hd v)

private theorem local_coeff (S : Set ι) [DecidablePred (· ∈ S)] (q₀ : Config ι n)
    (a : Smooth ℝ ι n 1) (I : Idx ι n 1) (u v : ι → Amb n) (huv : Set.EqOn u v S) :
    (localOneForm S q₀ a).coeff I u = (localOneForm S q₀ a).coeff I v := by
  have hfr : freeze S q₀ u = freeze S q₀ v := by
    funext x
    by_cases hx : x ∈ S
    · simp [freeze_apply, hx, huv hx]
    · simp [freeze_apply, hx]
  unfold Smooth.coeff
  simp only [localOneForm, Function.comp_apply, hfr, compContinuousLinearMapCLM_apply,
    compContinuousLinearMap_apply]
  congr 1
  funext k
  by_cases hk : (I k).1 ∈ S
  · simp only [Function.comp_apply, ambFrame, huv hk]
  · have hz (v : ι → Amb n) :
        speedMap (fun x => if x ∈ S then 1 else 0) (ambFrame v (I k)) = 0 := by
      classical
      funext x
      by_cases hx : x = (I k).1
      · subst x
        simp [speedMap, hk]
      · simp only [speedMap, ContinuousLinearMap.pi_apply, _root_.smul_apply,
          ContinuousLinearMap.proj_apply, ambFrame, Pi.single_eq_of_ne hx, smul_zero, Pi.zero_apply]
    change speedMap _ (ambFrame u (I k)) = speedMap _ (ambFrame v (I k))
    rw [hz, hz]

private theorem local_coeff_zero (S : Set ι) [DecidablePred (· ∈ S)] (q₀ : Config ι n)
    (a : Smooth ℝ ι n 1) (I : Idx ι n 1) (hI : (I 0).1 ∉ S) :
    (localOneForm S q₀ a).coeff I = 0 := by
  funext u
  simp only [Smooth.coeff, localOneForm, Function.comp_apply, compContinuousLinearMapCLM_apply,
    compContinuousLinearMap_apply]
  apply MultilinearMap.map_coord_zero (i := 0)
  classical
  funext x
  by_cases hx : x = (I 0).1
  · subst x
    simp [speedMap, hI]
  · change speedMap (fun x => if x ∈ S then 1 else 0) (ambFrame u (I 0)) x = 0
    simp only [speedMap, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, ambFrame, Pi.single_eq_of_ne hx, smul_zero]

private noncomputable def scalarSource (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (w : ι → ℝ) (a : Smooth ℝ ι n 1) (S : Set ι) [DecidablePred (· ∈ S)]
    (u : ι → Amb n) : ℝ :=
  ∑ b : ι × Fin n, if b.1 ∈ S then
    w b.1 * (fderiv ℝ (pairPotential β c g) u (ambFrame u b) * a.coeff (fun _ => b) u -
      fderiv ℝ (a.coeff (fun _ => b)) u (ambFrame u b)) else 0

private theorem scalarSource_smooth (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (w : ι → ℝ) (a : Smooth ℝ ι n 1) (S : Set ι) [DecidablePred (· ∈ S)] :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (scalarSource β c g w a S) := by
  apply ContDiff.sum
  intro b _
  by_cases hb : b.1 ∈ S
  · simp only [ite_eq_left hb]
    exact contDiff_const.mul
      (((((pair_smooth β c g).fderiv_right (by simp)).clm_apply (smooth_ambFrame b)).mul
        (smooth_coeff a _)).sub
        (((smooth_coeff a _).fderiv_right (by simp)).clm_apply (smooth_ambFrame b)))
  · simpa only [ite_eq_right hb] using
      (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : ι → Amb n => (0 : ℝ)))

private theorem scalarSource_local (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (w : ι → ℝ) (a : Smooth ℝ ι n 1)
    (S N : Set ι) [DecidablePred (· ∈ S)] (q₀ : Config ι n)
    (hSN : S ⊆ N) (hN : ∀ x ∈ S, ∀ y, c x y ≠ 0 → y ∈ N) :
    ∀ u v, Set.EqOn u v N → scalarSource β c g w (localOneForm S q₀ a) S u =
      scalarSource β c g w (localOneForm S q₀ a) S v := by
  intro u v huv
  unfold scalarSource
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b.1 ∈ S
  · have hf : ambFrame u b = ambFrame v b := by simp [ambFrame, huv (hSN hb)]
    have he : ∀ z, z ≠ b.1 → ambFrame v b z = 0 := by
      classical
      intro z hz
      simp [ambFrame, Pi.single_eq_of_ne hz]
    rw [ite_eq_left hb, ite_eq_left hb, hf, pair_deriv_local β c g hc N (hN _ hb) _ _ _ he huv,
      local_coeff S q₀ a _ u v (huv.mono hSN)]
    rw [fderiv_local ((smooth_coeff _ _).differentiable (by simp)) S
      (local_coeff S q₀ a _) (huv.mono hSN)]
  · simp [hb]

private theorem scalarSource_eq (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : (ι → Amb n) → ℝ) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (P S : Set ι) [DecidablePred (· ∈ S)] (hP : ∀ u v, Set.EqOn u v P → K u = K v)
    (hSP : Disjoint S P) (w : ι → ℝ) (a : Smooth ℝ ι n 1) (q₀ q : Config ι n) (I : Idx ι n 0) :
    scalarSource β c g w (localOneForm S q₀ a) S (ambient q) =
      (localOneForm S q₀ a).codiff (fun u => pairPotential β c g u + K u) w q I := by
  unfold scalarSource Smooth.codiff
  apply Finset.sum_congr rfl
  intro b _
  have hc : Fin.cons b I = (fun _ => b) := by
    rw [eq_at_singleton_index (Fin.cons b I)]
    rfl
  rw [hc]
  by_cases hb : b.1 ∈ S
  · have hnot : b.1 ∉ P := fun h => Set.disjoint_left.mp hSP hb h
    have hz := frame_deriv_zero_of_local (hK.differentiable (by simp)) P hP q b hnot
    rw [ite_eq_left hb]
    change _ = w b.1 * (fderiv ℝ (pairPotential β c g + K) (ambient q) (frame q b) *
      (localOneForm S q₀ a).coeff (fun _ => b) (ambient q) -
      fderiv ℝ ((localOneForm S q₀ a).coeff (fun _ => b)) (ambient q) (frame q b))
    rw [fderiv_add ((pair_smooth β c g).differentiable (by simp) _) (hK.differentiable (by simp) _),
      _root_.add_apply, hz, add_zero]
    rfl
  · rw [ite_eq_right hb]
    change 0 = w b.1 * (_ * (localOneForm S q₀ a).coeff (fun _ => b) (ambient q) -
      fderiv ℝ ((localOneForm S q₀ a).coeff (fun _ => b)) (ambient q) (frame q b))
    rw [local_coeff_zero S q₀ a _ hb]
    simp

private theorem zero_form_ext_eq (b : Smooth ℝ ι n 0) (w : ι → ℝ)
    (q : Config ι n) (I : Idx ι n 1) :
    b.ext w q I = w (I 0).1 * fderiv ℝ (b.coeff (fun k => k.elim0)) (ambient q)
      (frame q (I 0)) := by
  let e := ContinuousAlternatingMap.apply ℝ (ι → Amb n) ℝ (fun k : Fin 0 => k.elim0)
  have hEq : b.coeff (fun k => k.elim0) = e ∘ b.toFun := by
    funext u
    change b.toFun u _ = b.toFun u _
    congr 1
    funext k
    exact k.elim0
  rw [hEq, (e.hasFDerivAt.comp _ ((b.smooth.differentiable (by simp) _).hasFDerivAt)).fderiv]
  change (∑ k : Fin 1, (-1 : ℝ) ^ (k : ℕ) * w (I k).1 *
    fderiv ℝ b.toFun (ambient q) (frame q (I k)) (fun l => frame q (I (k.succAbove l)))) = _
  rw [Fin.sum_univ_one]
  change 1 * w (I 0).1 * _ = _
  rw [one_mul]
  apply congrArg (fun z : ℝ => w (I 0).1 * z)
  change fderiv ℝ b.toFun (ambient q) (frame q (I 0)) _ =
    fderiv ℝ b.toFun (ambient q) (frame q (I 0)) (fun k => k.elim0)
  exact congrArg (fun v : Fin 0 → ι → Amb n =>
    fderiv ℝ b.toFun (ambient q) (frame q (I 0)) v) (Subsingleton.elim _ _)

theorem source_support (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (K : (ι → Amb n) → ℝ)
    (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (P S N : Set ι)
    (hP : ∀ u v, Set.EqOn u v P → K u = K v) (hSP : Disjoint S P)
    (hSN : S ⊆ N) (hN : ∀ x ∈ S, ∀ y, c x y ≠ 0 → y ∈ N)
    (q₀ : Config ι n) (w : ι → ℝ) (a : Smooth ℝ ι n 1)
    (ha : ∀ q I, (I 0).1 ∉ S → a.val q I = 0)
    (hl : ∀ q q', Set.EqOn q q' S → a.val q = a.val q') :
    let U := fun u => pairPotential β c g u + K u
    let ν := expLaw U
    ∃ b : Smooth ℝ ι n 0, IsFiniteMeasure ν ∧
      GraphAdjoint (extGraph ℝ ν w 0) (cls ν a.val) (cls ν b.val) ∧
      (∀ q I, (I 0).1 ∉ N → b.ext w q I = 0) ∧
      ∀ q J, (∃ k, (J k).1 ∉ S) → a.ext w q J = 0 := by
  classical
  dsimp only
  let U := fun u => pairPotential β c g u + K u
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := (pair_smooth β c g).add hK
  let a' := localOneForm S q₀ a
  have hval : a'.val = a.val := localOneForm_val S q₀ a ha hl
  obtain ⟨⟨b, hb⟩, hg⟩ := SmoothFormCodiff.proof ℝ ι n 0 U hU w a'
  rw [hval, ← hb] at hg
  refine ⟨b, finite_expLaw hU.continuous, hg, ?_, ?_⟩
  · intro q I hI
    let B := scalarSource β c g w a' S
    have hB := (scalarSource_smooth β c g w a' S).differentiable (by simp)
    have hloc := scalarSource_local β c g hc w a S N q₀ hSN hN
    have hb' (r : Config ι n) : b.coeff (fun k => k.elim0) (ambient r) = B (ambient r) :=
      (congrFun (congrFun hb r) _).trans (scalarSource_eq β c g K hK P S hP hSP w a q₀ r _).symm
    rw [zero_form_ext_eq, frame_deriv_congr ((smooth_coeff b _).differentiable (by simp))
      hB hb', frame_deriv_zero_of_local hB N hloc q _ hI, mul_zero]
  · rw [← SmoothFormRestrict.proof ℝ ι n 1 w a' a hval]
    exact localOneForm_ext S q₀ a w

end SigmaModel.ScreenLocalTail
