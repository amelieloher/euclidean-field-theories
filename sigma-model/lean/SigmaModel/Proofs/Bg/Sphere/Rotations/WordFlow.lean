module

public import SigmaModel.Proofs.Bg.Sphere.Rotations.Calculus
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Mixed
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Words
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# RotWordFlow

Successive differences take the earliest rotation first at L3002–L3021 and
L4100. At general times, the subsequent rotations conjugate each generator as
described at L3010.
-/

public section

namespace SigmaModel.Bg
namespace RotationWords

open ContinuousLinearMap NormedSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private noncomputable def move (c : Letter ι n) (t : ℝ) (q : ι → Amb n) : ι → Amb n :=
  Function.update q c.1 (exp (t • c.2) (q c.1))

omit [Fintype ι] in
private theorem move_zero (c : Letter ι n) (q : ι → Amb n) : move c 0 q = q := by
  unfold move
  have h := DFunLike.congr_fun (rotationExp_zero c.2) (q c.1)
  rw [h, one_apply_eq_self, Function.update_eq_self]

private theorem hasDerivAt_move (c : Letter ι n) (t : ℝ) (q : ι → Amb n) :
    HasDerivAt (fun s => move c s q) (siteGenerator c.1 c.2 (move c t q)) t := by
  apply hasDerivAt_pi.mpr
  intro y
  by_cases h : y = c.1
  · subst y
    simpa [move, siteGenerator] using hasDerivAt_rotationExp_apply c.2 t (q c.1)
  · simpa [move, siteGenerator, Function.update_of_ne h, Pi.single_eq_of_ne h] using
      hasDerivAt_const t (q y)

private theorem contDiff_move (c : Letter ι n) (k : ℕ) :
    ContDiff ℝ k (fun p : ℝ × (ι → Amb n) => move c p.1 p.2) := by
  apply contDiff_pi.mpr
  intro y
  by_cases h : y = c.1
  · subst y
    have he : ContDiff ℝ k (exp : (Amb n →L[ℝ] Amb n) → Amb n →L[ℝ] Amb n) :=
      contDiff_iff_contDiffAt.mpr fun A => (exp_analytic (𝕂 := ℝ) A).contDiffAt
    simpa [move] using
      (he.comp (contDiff_fst.smul (contDiff_const (c := c.2)))).clm_apply
        ((proj c.1 : (ι → Amb n) →L[ℝ] Amb n).contDiff.comp contDiff_snd)
  · rw [show (fun p : ℝ × (ι → Amb n) => move c p.1 p.2 y) =
      fun p => p.2 y from funext fun p => Function.update_of_ne h _ _]
    exact (proj y : (ι → Amb n) →L[ℝ] Amb n).contDiff.comp contDiff_snd

private theorem contDiff_rotFlow (w : List (Letter ι n)) (k : ℕ) :
    ContDiff ℝ k (fun p : (Fin w.length → ℝ) × (ι → Amb n) => rotFlow w p.1 p.2) := by
  induction w with
  | nil => exact contDiff_snd
  | cons c w ih =>
    have ht : ContDiff ℝ k (fun p : (Fin (w.length + 1) → ℝ) × (ι → Amb n) =>
        Fin.tail p.1) := contDiff_pi.mpr fun j =>
      (proj j.succ : (Fin (w.length + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
    let p₀ : (Fin (w.length + 1) → ℝ) →L[ℝ] ℝ := proj 0
    have hm := (contDiff_move c k).comp
      ((p₀.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    exact ih.comp (ht.prodMk hm)

private theorem contDiff_flowTest (w : List (Letter ι n)) (F : (ι → Amb n) → E)
    (q : ι → Amb n) (k : ℕ) (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (fun a => F (rotFlow w a q)) :=
  hF.comp ((contDiff_rotFlow w k).comp (contDiff_id.prodMk contDiff_const))

private noncomputable def moveIso (c : Letter ι n) (h : SpinSkew c.2)
    (t : ℝ) (x : ι) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  if x = c.1 then rotationExpIso c.2 h t else LinearIsometryEquiv.refl ℝ _

omit [Fintype ι] in
private theorem moveIso_apply (c : Letter ι n) (h : SpinSkew c.2)
    (t : ℝ) (q : ι → Amb n) (x : ι) : moveIso c h t x (q x) = move c t q x := by
  by_cases hx : x = c.1
  · subst x
    simp only [moveIso, ite_true, move, Function.update_self]
    exact rotationExpIso_apply _ _ _ _
  · simp [moveIso, move, hx]

private noncomputable def flowIso :
    (w : List (Letter ι n)) → (∀ c ∈ w, SpinSkew c.2) →
      (Fin w.length → ℝ) → ι → Amb n ≃ₗᵢ[ℝ] Amb n
  | [], _, _, _ => LinearIsometryEquiv.refl ℝ _
  | c :: w, h, a, x =>
    (moveIso c (h c (by simp)) (a 0) x).trans
      (flowIso w (fun d hd => h d (List.mem_cons_of_mem _ hd)) (Fin.tail a) x)

omit [Fintype ι] in
private theorem flowIso_apply (w : List (Letter ι n)) (h : ∀ c ∈ w, SpinSkew c.2)
    (a : Fin w.length → ℝ) (q : ι → Amb n) (x : ι) :
    flowIso w h a x (q x) = rotFlow w a q x := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    simp only [flowIso, LinearIsometryEquiv.trans_apply, moveIso_apply]
    exact ih _ _ _

omit [Fintype ι] in
private theorem rotFlow_zero (w : List (Letter ι n)) (q : ι → Amb n) :
    rotFlow w 0 q = q := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    change rotFlow w 0 (move c 0 q) = q
    rw [move_zero, ih]

omit [Fintype ι] in
private theorem flowIso_zero (w : List (Letter ι n)) (h : ∀ c ∈ w, SpinSkew c.2) (x : ι) :
    flowIso w h 0 x = LinearIsometryEquiv.refl ℝ _ := by
  apply LinearIsometryEquiv.ext
  intro v
  exact (flowIso_apply w h 0 (fun _ => v) x).trans
    (congrFun (rotFlow_zero w (fun _ => v)) x)

private noncomputable def conjugateLetter (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (c : Letter ι n) :
    Letter ι n := (c.1, (g c.1).conjStarAlgEquiv c.2)

omit [Fintype ι] [DecidableEq ι] in
private theorem conjugateLetter_skew (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (c : Letter ι n) (h : SpinSkew c.2) : SpinSkew (conjugateLetter g c).2 := by
  intro u v
  let e := g c.1
  change inner ℝ (e (c.2 (e.symm u))) v = -inner ℝ u (e (c.2 (e.symm v)))
  calc
    _ = inner ℝ (c.2 (e.symm u)) (e.symm v) := by
      rw [← e.inner_map_map (c.2 (e.symm u)) (e.symm v), e.apply_symm_apply]
    _ = -inner ℝ (e.symm u) (c.2 (e.symm v)) := h _ _
    _ = _ := by rw [← e.inner_map_map, e.apply_symm_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem conjugateLetter_norm_le (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (c : Letter ι n) :
    ‖(conjugateLetter g c).2‖ ≤ ‖c.2‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖g c.1 (c.2 ((g c.1).symm v))‖ ≤ _
  rw [(g c.1).norm_map, ← (g c.1).symm.norm_map v]
  exact c.2.le_opNorm _

omit [Fintype ι] [DecidableEq ι] in
private theorem conjugateLetter_norm (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (c : Letter ι n) :
    ‖(conjugateLetter g c).2‖ = ‖c.2‖ := by
  refine le_antisymm (conjugateLetter_norm_le g c) ?_
  refine opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  calc
    ‖c.2 v‖ = ‖(conjugateLetter g c).2 (g c.1 v)‖ := by
      simp [conjugateLetter]
    _ ≤ ‖(conjugateLetter g c).2‖ * ‖g c.1 v‖ := le_opNorm _ _
    _ = _ := by rw [(g c.1).norm_map]

private noncomputable def flowLetters :
    (w : List (Letter ι n)) → (∀ c ∈ w, SpinSkew c.2) →
      (Fin w.length → ℝ) → Fin w.length → Letter ι n
  | [], _, _ => fun i => i.elim0
  | c :: w, h, a => Fin.cons
    (conjugateLetter (flowIso w (fun d hd => h d (List.mem_cons_of_mem _ hd)) (Fin.tail a)) c)
    (flowLetters w (fun d hd => h d (List.mem_cons_of_mem _ hd)) (Fin.tail a))

omit [Fintype ι] in
private theorem flowLetters_data (w : List (Letter ι n)) (h : ∀ c ∈ w, SpinSkew c.2)
    (a : Fin w.length → ℝ) (j : Fin w.length) :
    SpinSkew (flowLetters w h a j).2 ∧ (flowLetters w h a j).1 = (w.get j).1 ∧
      ‖(flowLetters w h a j).2‖ = ‖(w.get j).2‖ := by
  induction w with
  | nil => exact j.elim0
  | cons c w ih =>
    cases j using Fin.cases with
    | zero => exact ⟨conjugateLetter_skew _ _ (h c (by simp)), rfl, conjugateLetter_norm _ _⟩
    | succ j => exact ih _ _ j

omit [Fintype ι] in
private theorem flowLetters_zero (w : List (Letter ι n)) (h : ∀ c ∈ w, SpinSkew c.2) :
    flowLetters w h 0 = w.get := by
  funext j
  induction w with
  | nil => exact j.elim0
  | cons c w ih =>
    cases j using Fin.cases with
    | zero =>
      change conjugateLetter (flowIso w _ 0) c = c
      simp [conjugateLetter, flowIso_zero]
    | succ j => exact ih _ j

omit [Fintype ι] in
private theorem flowLetters_cons_time (c : Letter ι n) (w : List (Letter ι n))
    (h : ∀ d ∈ c :: w, SpinSkew d.2) (a : Fin (w.length + 1) → ℝ) (t : ℝ) :
    flowLetters (c :: w) h (Fin.cons t (Fin.tail a)) = flowLetters (c :: w) h a := by
  simp only [flowLetters, Fin.tail_cons]

private theorem head_derivative (c : Letter ι n) (w : List (Letter ι n))
    (h : ∀ d ∈ c :: w, SpinSkew d.2) (a : Fin (w.length + 1) → ℝ)
    (q : ι → Amb n) (G : (ι → Amb n) → E) (hG : ContDiff ℝ 1 G) :
    deriv (fun t => G (rotFlow (c :: w) (Fin.cons t (Fin.tail a)) q)) (a 0) =
      rotDeriv (flowLetters (c :: w) h a 0).1 (flowLetters (c :: w) h a 0).2
        G (rotFlow (c :: w) a q) := by
  let g := flowIso w (fun d hd => h d (List.mem_cons_of_mem _ hd)) (Fin.tail a)
  have hf (v : ι → Amb n) : rotFlow w (Fin.tail a) v = fun x => g x (v x) :=
    funext fun x => (flowIso_apply w _ _ v x).symm
  let G' : (ι → Amb n) → E := fun v => G (fun x => g x (v x))
  have hG' : ContDiff ℝ 1 G' := hG.comp (contDiff_pi.mpr fun x =>
    (g x).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (proj x : (ι → Amb n) →L[ℝ] Amb n).contDiff)
  have hderiv := (hG'.differentiable (by simp) (move c (a 0) q)).hasFDerivAt.comp_hasDerivAt
    (a 0) (hasDerivAt_move c (a 0) q)
  have he : deriv (fun t => G (rotFlow (c :: w) (Fin.cons t (Fin.tail a)) q)) (a 0) =
      rotDeriv c.1 c.2 G' (move c (a 0) q) := by
    have hh : (fun t => G (rotFlow (c :: w) (Fin.cons t (Fin.tail a)) q)) =
        G' ∘ (fun t => move c t q) := by
      funext t
      change G (rotFlow w (Fin.tail (Fin.cons t (Fin.tail a))) (move c t q)) = _
      rw [Fin.tail_cons, hf]
      rfl
    exact (congrArg (fun H => deriv H (a 0)) hh).trans hderiv.deriv
  rw [he, RotationCovariance.proof n g c.1 c.2 G hG]
  change _ = rotDeriv c.1 ((g c.1).conjStarAlgEquiv c.2) G
    (rotFlow w (Fin.tail a) (move c (a 0) q))
  rw [hf]
  rfl

private noncomputable def tailInsert (k : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  pi (Fin.cons 0 fun i => proj i)

private theorem tailInsert_apply (k : ℕ) (v : Fin k → ℝ) :
    tailInsert k v = Fin.cons 0 v := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem tailInsert_add (k : ℕ) (v : Fin k → ℝ) (t : ℝ) :
    tailInsert k v + Pi.single (0 : Fin (k + 1)) t = Fin.cons t v := by
  rw [tailInsert_apply]
  funext i
  cases i using Fin.cases <;> simp

private theorem tailInsert_direction (k : ℕ) (j : Fin k) :
    tailInsert k (Pi.single j (1 : ℝ)) = Pi.single j.succ 1 := by
  rw [tailInsert_apply]
  funext i
  cases i using Fin.cases <;> simp [Pi.single_apply]

private theorem headInsert_add (k : ℕ) (v : Fin k → ℝ) (t : ℝ) :
    (ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) => ℝ) 0) t + Fin.cons 0 v =
      Fin.cons t v := by
  funext i
  cases i using Fin.cases <;> simp

private theorem sorted_tail_indices {k : ℕ} (j : Fin k) (l : List (Fin (k + 1)))
    (h : (j.succ :: l).Pairwise (· ≤ ·)) :
    ∃ l' : List (Fin k), j.succ :: l = (j :: l').map Fin.succ := by
  suffices ∃ l' : List (Fin k), l = l'.map Fin.succ by
    obtain ⟨l', rfl⟩ := this
    exact ⟨l', rfl⟩
  have hn (i : Fin (k + 1)) (hi : i ∈ l) : i ≠ 0 :=
    fun he => by simpa [he] using (List.pairwise_cons.mp h).1 _ hi
  clear h
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons i l ih =>
    obtain ⟨l', hl'⟩ := ih (fun a ha => hn a (List.mem_cons_of_mem _ ha))
    cases i using Fin.cases with
    | zero => exact (hn 0 (by simp) rfl).elim
    | succ i => exact ⟨i :: l', congrArg (List.cons i.succ) hl'⟩

private theorem directionWord_head {k : ℕ} (l : List (Fin (k + 1)))
    (F : (Fin (k + 1) → ℝ) → E) (a : Fin (k + 1) → ℝ)
    (hF : ContDiff ℝ (l.length + 1 : ℕ) F) :
    directionWord ((0 :: l).map (fun j => Pi.single j (1 : ℝ))) F a =
      deriv (fun t => directionWord (l.map (fun j => Pi.single j (1 : ℝ))) F
        (Fin.cons t (Fin.tail a))) (a 0) := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) => ℝ) 0
  let G := directionWord (l.map (fun j => Pi.single j (1 : ℝ))) F
  have hG : DifferentiableAt ℝ G a := by
    refine (contDiffAt_directionWord _ _ _ 1 ?_).differentiableAt (by simp)
    simpa only [List.length_map, Nat.add_comm 1 l.length] using hF.contDiffAt (x := a)
  have hh (t : ℝ) : L t + Fin.cons 0 (Fin.tail a) = Fin.cons t (Fin.tail a) :=
    headInsert_add k _ t
  have hL : HasDerivAt (fun t => Fin.cons t (Fin.tail a)) (L 1) (a 0) := by
    exact (funext hh) ▸ (L.hasFDerivAt.add_const (Fin.cons 0 (Fin.tail a))).hasDerivAt
  have hd := (show HasFDerivAt G (fderiv ℝ G a) (Fin.cons (a 0) (Fin.tail a)) by
    rw [Fin.cons_self_tail]
    exact hG.hasFDerivAt).comp_hasDerivAt (a 0) hL
  simp only [List.map_cons, directionWord]
  exact hd.deriv.symm

private theorem directionWord_flow_tail (c : Letter ι n) (w : List (Letter ι n))
    (l : List (Fin w.length)) (F : (ι → Amb n) → E) (hF : ContDiff ℝ l.length F)
    (a : Fin (w.length + 1) → ℝ) (q : ι → Amb n) :
    directionWord (l.map (fun j => Pi.single j.succ (1 : ℝ)))
      (fun z => F (rotFlow (c :: w) z q)) a =
    directionWord (l.map (fun j => Pi.single j (1 : ℝ)))
      (fun z => F (rotFlow w z (move c (a 0) q))) (Fin.tail a) := by
  let L := tailInsert w.length
  let b : Fin (w.length + 1) → ℝ := Pi.single 0 (a 0)
  let G := fun z => F (rotFlow (c :: w) z q)
  let l' := l.map (fun j => Pi.single j (1 : ℝ))
  have hd : l'.map L = l.map (fun j => Pi.single j.succ (1 : ℝ)) := by
    simp only [l', List.map_map, Function.comp_def, tailInsert_direction, L]
  have hg (z : Fin w.length → ℝ) : G (L z + b) = F (rotFlow w z (move c (a 0) q)) := by
    rw [show L z + b = Fin.cons (a 0) z from tailInsert_add _ _ _]
    rfl
  have ha : L (Fin.tail a) + b = a :=
    (tailInsert_add w.length (Fin.tail a) (a 0)).trans (Fin.cons_self_tail a)
  have hh := directionWord_affine L b l' G (by
    simpa only [l', List.length_map] using contDiff_flowTest (c :: w) F q l.length hF)
  rw [funext hg, hd] at hh
  simpa only [G, l', ha] using (congrFun hh (Fin.tail a)).symm

private theorem directionWord_flow_sorted (w : List (Letter ι n))
    (h : ∀ c ∈ w, SpinSkew c.2) (l : List (Fin w.length)) (hl : l.Pairwise (· ≤ ·))
    (F : (ι → Amb n) → E) (hF : ContDiff ℝ l.length F)
    (a : Fin w.length → ℝ) (q : ι → Amb n) :
    directionWord (l.map (fun j => Pi.single j (1 : ℝ))) (fun z => F (rotFlow w z q)) a =
      rotWord (l.map (flowLetters w h a)) F (rotFlow w a q) := by
  induction w generalizing q F with
  | nil =>
    cases l with
    | nil => simp only [List.map_nil, directionWord, rotWord]
    | cons i l => exact i.elim0
  | cons c w ih =>
    induction l generalizing a q F with
    | nil => simp only [List.map_nil, directionWord, rotWord]
    | cons i l il =>
      cases i using Fin.cases with
      | zero =>
        have hFl : ContDiff ℝ l.length F := hF.of_le (by simp)
        have hdir (t : ℝ) :
            directionWord (l.map (fun j => Pi.single j (1 : ℝ)))
              (fun z => F (rotFlow (c :: w) z q)) (Fin.cons t (Fin.tail a)) =
            rotWord (l.map (flowLetters (c :: w) h a)) F
              (rotFlow (c :: w) (Fin.cons t (Fin.tail a)) q) := by
          rw [il hl.tail F hFl (Fin.cons t (Fin.tail a)) q,
            flowLetters_cons_time]
        have hG : ContDiff ℝ 1 (rotWord (l.map (flowLetters (c :: w) h a)) F) :=
          contDiff_rotWord _ F 1 (by simpa [Nat.add_comm] using hF)
        have hH : ContDiff ℝ (l.length + 1 : ℕ) (fun z => F (rotFlow (c :: w) z q)) :=
          contDiff_flowTest (c :: w) F q (l.length + 1) hF
        have hh := directionWord_head l _ a hH
        exact hh.trans ((congrArg (fun H => deriv H (a 0)) (funext hdir)).trans
          (head_derivative c w h a q _ hG))
      | succ i =>
        obtain ⟨l', he⟩ := sorted_tail_indices i l hl
        have hl' : (i :: l').Pairwise (· ≤ ·) := by
          rw [he, List.pairwise_map] at hl
          exact hl.imp fun h => Fin.succ_le_succ_iff.mp h
        have hF' : ContDiff ℝ (i :: l').length F := by rwa [he, List.length_map] at hF
        simp only [he, List.map_map, Function.comp_def]
        rw [directionWord_flow_tail c w (i :: l') F hF']
        exact ih _ _ hl' F hF' (Fin.tail a) (move c (a 0) q)

end RotationWords

open RotationWords

theorem RotWordFlow.proof : RotWordFlow.Stmt := by
  intro ι E _ _ _ _ n w F q hw
  let b (j : Fin w.length) : Fin w.length → ℝ := Pi.single j 1
  constructor
  · intro hF
    have hsort : (List.ofFn (fun j : Fin w.length => j)).Pairwise (· ≤ ·) :=
      (monotone_id.sortedLE_ofFn).pairwise
    have he := directionWord_flow_sorted w hw _ hsort F (by simpa using hF) 0 q
    simp only [List.map_ofFn, Function.comp_def, flowLetters_zero, List.ofFn_get,
      rotFlow_zero] at he
    exact (directionWord_ofFn w.length b _ 0 (contDiff_flowTest w F q _ hF)).symm.trans he
  · intro m hF a j
    let σ := Tuple.sort j
    let l := List.ofFn (j ∘ σ)
    have hl : l.length = m := List.length_ofFn
    have hsort : l.Pairwise (· ≤ ·) := (Tuple.monotone_sort j).sortedLE_ofFn.pairwise
    let H := fun z => F (rotFlow w z q)
    have hH := contDiff_flowTest w F q m hF
    have hp : (l.map b).Perm (List.ofFn (b ∘ j)) := by
      rw [show l = List.ofFn (j ∘ σ) from rfl, List.map_ofFn]
      exact σ.ofFn_comp_perm (b ∘ j)
    refine ⟨l.map (flowLetters w hw a), by simp [hl], ?_, ?_⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      obtain ⟨hs, hx, hn⟩ := flowLetters_data w hw a (j (σ k))
      exact ⟨hs, σ k, hx, hn⟩
    · change iteratedFDeriv ℝ m H a (b ∘ j) = _
      rw [← directionWord_ofFn m (b ∘ j) H a hH]
      have he := directionWord_perm H hp a (by simpa [hl] using hH.contDiffAt (x := a))
      exact (he.eq_of_nhds).symm.trans
        (directionWord_flow_sorted w hw l hsort F (by simpa [hl] using hF) a q)

end SigmaModel.Bg

