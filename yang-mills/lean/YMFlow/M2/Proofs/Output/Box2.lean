module

public import YMFlow.M2.Proofs.Output.Box
import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc16
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep06

/-!
# The box argument

For a field `U` of a torus of side `L`, `P` its periodic extension and `E` a finite set of links between the cubes
`[-(R-s), R-s]⁴` and `[-(R+s), R+s]⁴`, the field `cut P E` (equal to `P` on `E`, flat elsewhere) is finitely
different from the flat field, and `W(cut P E) - W(1) = (2k)⁴ W^Λ(U) + O(k³)` for `R = kL` (`box_estimate`): the
terms `a_X(θ_x ·)` with `x + X` inside the cube are those of `(2k)⁴` periods, the others lie in a layer of width
`O(s + d(X))` around the boundary. The pull by a point symmetry maps the cut of `U` to the cut of the pulled field
on the image set, and `LocalAction.symm` gives `W^Λ(U^σ) = W^Λ(U)` (`onTorus_pull`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Σ_X (d(X) + 1)^k ‖a_X‖_{C^0}` converges. -/
theorem summable_d_pow (W : LocalTerms N c Cj) (k : ℕ) :
    Summable fun X : Finset (Link ℤ) => ((dOrigin X : ℝ) + 1) ^ k * (cNorm (W.a X) X 0).toReal := by
  have hs := ENNReal.summable_toReal (Lib.OneStep.weighted_ne_top W 0)
  have hc := W.c_pos
  refine Summable.of_nonneg_of_le (fun X => mul_nonneg (by positivity) ENNReal.toReal_nonneg) (fun X => ?_)
    (hs.mul_left ((k.factorial : ℝ) * Real.exp c / c ^ k))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  set d : ℝ := (dOrigin X : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h4 := Real.pow_div_factorial_le_exp (c * (d + 1)) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hck : 0 < c ^ k := pow_pos hc k
  rw [div_le_iff₀ hf, mul_pow] at h4
  have h7 : Real.exp (c * (d + 1)) = Real.exp c * Real.exp (c * d) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h7] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hck]
  calc (d + 1) ^ k * c ^ k = c ^ k * (d + 1) ^ k := mul_comm _ _
    _ ≤ Real.exp c * Real.exp (c * d) * k.factorial := h4
    _ = k.factorial * Real.exp c * Real.exp (c * d) := by ring

/-- The field equal to `P` on `E` and flat elsewhere. -/
@[expose] def cut (P : Field ℤ (SU N)) (E : Finset (Link ℤ)) : Field ℤ (SU N) :=
  fun e => if e ∈ E then P e else 1

theorem finDiff_cut (P : Field ℤ (SU N)) (E : Finset (Link ℤ)) : FinDiff 1 (cut P E) := by
  refine (E.finite_toSet).subset fun e he => ?_
  by_contra h
  exact he (by simp [cut, show e ∉ E from h])

theorem mem_ball_coord {X : Finset (Link ℤ)} {f : Link ℤ} (hf : f ∈ X) (i : Dir) :
    -(dOrigin X : ℤ) ≤ f.1 i ∧ f.1 i ≤ dOrigin X := by
  have h := Lib.Graphs.subset_ballLinks X hf
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at h
  exact h.1 i

theorem not_mem_cubeI {R : ℤ} {x : Pt ℤ} : x ∉ Lib.Misc.cubeI R ↔ ∃ i, x i < -R ∨ R < x i := by
  rw [mem_cubeI]
  push Not
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : -R ≤ x i
    · exact ⟨i, Or.inr (hi h)⟩
    · exact ⟨i, Or.inl (lt_of_not_ge h)⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, fun h => ?_⟩
    omega

theorem card_cubeI_le {R : ℤ} (hR : 0 ≤ R) (d : ℕ) :
    ((Lib.Misc.cubeI (R + d)).card : ℝ) ≤ (2 * R + 1) ^ 4 * 16 * ((d : ℝ) + 1) ^ 4 := by
  rw [card_cubeI (by positivity)]
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (0 : ℝ) ≤ 2 * ((R + d : ℤ) : ℝ) + 1 := by push_cast; positivity
  have h2 : 2 * ((R + d : ℤ) : ℝ) + 1 ≤ (2 * R + 1) * (2 * ((d : ℝ) + 1)) := by
    push_cast
    have : (0 : ℝ) ≤ R := by exact_mod_cast hR
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  calc (2 * ((R + d : ℤ) : ℝ) + 1) ^ 4 ≤ ((2 * R + 1) * (2 * ((d : ℝ) + 1))) ^ 4 := pow_le_pow_left₀ h1 h2 4
    _ = (2 * R + 1) ^ 4 * 16 * ((d : ℝ) + 1) ^ 4 := by ring

/-- **The box estimate.** -/
theorem box_estimate (W : LocalAction N c Cj) {L : ℕ+} (U : Field (Torus L) (SU N)) (k : ℕ)
    (E : Finset (Link ℤ)) (R s : ℤ) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (H1 : ∀ x ∈ Lib.Misc.cubeI (R - s), x ∈ cubeP k L ∧ ∀ i, (x, i) ∈ E)
    (H2 : ∀ x, x ∉ Lib.Misc.cubeI (R + s) → x ∉ cubeP k L ∧ ∀ i, (x, i) ∉ E) :
    |W.diff 1 (cut (periodic L U) E) - (2 * k) ^ 4 * W.onTorus U| ≤
      ∑' X, 2 * (cNorm (W.a X) X 0).toReal *
        ((Lib.Misc.cubeI (R + s + dOrigin X) \ Lib.Misc.cubeI (R - s - dOrigin X)).card : ℝ) := by
  set P := periodic L U
  set V := cut P E
  set m : Finset (Link ℤ) → ℝ := fun X => (cNorm (W.a X) X 0).toReal
  have hm0 : ∀ X, 0 ≤ m X := fun X => ENNReal.toReal_nonneg
  have hmb : ∀ X F, |W.a X F| ≤ m X := fun X F => by
    rw [← Real.norm_eq_abs]
    exact Lib.OneStep.norm_le_cNorm W.toLocalTerms X F
  -- outside
  have key1 : ∀ x X, x ∉ Lib.Misc.cubeI (R + s + dOrigin X) → W.a X (translate x V) = 0 := by
    intro x X hx
    rw [← W.flat X]
    refine W.dep X _ _ fun f hf => ?_
    have hf' : f ∈ X := hf
    obtain ⟨i, hi⟩ := not_mem_cubeI.1 hx
    have hb := mem_ball_coord hf' i
    have hout : f.1 + x ∉ Lib.Misc.cubeI (R + s) := not_mem_cubeI.2 ⟨i, by
      simp only [Pi.add_apply]
      omega⟩
    have := (H2 _ hout).2 f.2
    simp only [translate, V, cut, if_neg this]
    rfl
  -- inside
  have key2 : ∀ x X, x ∈ Lib.Misc.cubeI (R - s - dOrigin X) →
      x ∈ cubeP k L ∧ W.a X (translate x V) = W.a X (translate x P) := by
    intro x X hx
    rw [mem_cubeI] at hx
    refine ⟨(H1 x (mem_cubeI.2 fun i => ⟨by have := hx i; omega, by have := hx i; omega⟩)).1, ?_⟩
    refine W.dep X _ _ fun f hf => ?_
    have hf' : f ∈ X := hf
    have hin : f.1 + x ∈ Lib.Misc.cubeI (R - s) := mem_cubeI.2 fun i => by
      have := hx i
      have hb := mem_ball_coord hf' i
      simp only [Pi.add_apply]
      omega
    have := (H1 _ hin).2 f.2
    simp only [translate, V, cut, if_pos this]
  set T1 : Pt ℤ × Finset (Link ℤ) → ℝ := fun t => W.a t.2 (translate t.1 V)
  set T2 : Pt ℤ × Finset (Link ℤ) → ℝ := fun t => if t.1 ∈ cubeP k L then W.a t.2 (translate t.1 P) else 0
  have hR0 : 0 ≤ R + s := by omega
  have hsum1 : Summable fun X => m X * ((Lib.Misc.cubeI (R + s + dOrigin X)).card : ℝ) := by
    refine Summable.of_nonneg_of_le (fun X => mul_nonneg (hm0 X) (Nat.cast_nonneg _)) (fun X => ?_)
      ((summable_d_pow W.toLocalTerms 4).mul_left ((2 * (R + s : ℝ) + 1) ^ 4 * 16))
    have := card_cubeI_le hR0 (dOrigin X)
    push_cast at this
    calc m X * ((Lib.Misc.cubeI (R + s + dOrigin X)).card : ℝ)
        ≤ m X * ((2 * (R + s : ℝ) + 1) ^ 4 * 16 * ((dOrigin X : ℝ) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left this (hm0 X)
      _ = _ := by simp only [m]; ring
  have hsum2 : Summable fun X => m X * ((cubeP k L).card : ℝ) :=
    ((summable_d_pow W.toLocalTerms 0).mul_right ((cubeP k L).card : ℝ)).congr fun X => by simp [m]
  obtain ⟨hT1, -⟩ := tsum_bound (fun t => T1 (t.1, t.2)) m (fun X => Lib.Misc.cubeI (R + s + dOrigin X))
    (fun x X hx => key1 x X hx) (fun x X => hmb X _) hsum1
  obtain ⟨hT2, -⟩ := tsum_bound (fun t => T2 (t.1, t.2)) m (fun _ => cubeP k L)
    (fun x X hx => by simp [T2, hx]) (fun x X => by
      simp only [T2]
      split_ifs
      · exact hmb X _
      · rw [abs_zero]; exact hm0 X) hsum2
  -- the difference
  have hdiff : W.diff 1 V = ∑' t, T1 t := by
    unfold LocalTerms.diff
    refine tsum_congr fun t => ?_
    have : translate t.1 (1 : Field ℤ (SU N)) = 1 := rfl
    rw [this, W.flat, sub_zero]
  -- the main term
  have hmain : (2 * (k : ℝ)) ^ 4 * W.onTorus U = ∑' t, T2 t := by
    have hin : ∀ x, Summable fun X => T2 (x, X) := fun x => by
      by_cases hx : x ∈ cubeP k L
      · simp only [T2, hx, if_true]
        exact (Lib.OneStep.summable_a W.toLocalTerms _).of_norm
      · simp only [T2, hx, if_false]
        exact summable_zero
    rw [hT2.tsum_prod' hin]
    have e1 : ∀ x, ∑' X, T2 (x, X) = if x ∈ cubeP k L then ∑' X, W.a X (translate x P) else 0 := by
      intro x
      by_cases hx : x ∈ cubeP k L
      · simp only [T2, hx, if_true]
      · simp only [T2, hx, if_false, tsum_zero]
    simp_rw [e1]
    rw [tsum_eq_sum (s := cubeP k L) fun x hx => if_neg hx]
    rw [Finset.sum_congr rfl fun x hx => if_pos hx]
    unfold LocalTerms.onTorus
    have e2 : ∀ x : Pt ℤ, ∑' X, W.a X (translate x P) =
        (fun y : Pt (Torus L) => ∑' X, W.a X (translate (liftPt y) P)) (proj L x) := by
      intro x
      simp only
      congr 1
      funext X
      congr 1
      exact (translate_periodic_congr L U _ _ fun i => by rw [intCast_liftPt]; rfl).symm
    rw [Finset.sum_congr rfl fun x _ => e2 x,
      sum_cubeP L k (fun y => ∑' X, W.a X (translate (liftPt y) P))]
  rw [hdiff, hmain, ← hT1.tsum_sub hT2]
  have hsum3 : Summable fun X => 2 * m X *
      ((Lib.Misc.cubeI (R + s + dOrigin X) \ Lib.Misc.cubeI (R - s - dOrigin X)).card : ℝ) := by
    refine Summable.of_nonneg_of_le (fun X => by have := hm0 X; positivity) (fun X => ?_) (hsum1.mul_left 2)
    have : ((Lib.Misc.cubeI (R + s + dOrigin X) \ Lib.Misc.cubeI (R - s - dOrigin X)).card : ℝ) ≤
        ((Lib.Misc.cubeI (R + s + dOrigin X)).card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h0 := hm0 X
    nlinarith
  refine (tsum_bound (fun t => T1 t - T2 t) (fun X => 2 * m X)
    (fun X => Lib.Misc.cubeI (R + s + dOrigin X) \ Lib.Misc.cubeI (R - s - dOrigin X)) (fun x X hx => ?_) (fun x X => ?_)
    hsum3).2
  · rw [Finset.mem_sdiff, not_and_or, not_not] at hx
    rcases hx with hx | hx
    · have h1 := key1 x X hx
      have h2 : x ∉ cubeP k L := (H2 x fun h => hx (cubeI_mono (by omega) h)).1
      simp only [T1, T2, h1, h2, if_false, sub_zero]
    · obtain ⟨h1, h2⟩ := key2 x X hx
      simp only [T1, T2, h2, h1, if_true, sub_self]
  · calc |T1 (x, X) - T2 (x, X)| ≤ |T1 (x, X)| + |T2 (x, X)| := abs_sub _ _
      _ ≤ m X + m X := add_le_add (hmb X _) (by
          simp only [T2]
          split_ifs
          · exact hmb X _
          · rw [abs_zero]; exact hm0 X)
      _ = 2 * m X := by ring

/-! ## Point symmetries -/

theorem proj_sub_unit (L : ℕ+) (x : Pt ℤ) (j : Dir) : proj L (x - unit j) = proj L x - unit j := by
  funext k
  simp only [proj, Pi.sub_apply, unit, Pi.single_apply]
  split_ifs <;> push_cast <;> rfl

theorem periodic_pull {G : Type} [Group G] (L : ℕ+) (σ : PointSym) (U : Link (Torus L) → G) :
    periodic L ((σ.toSym : Sym (Torus L)).pull U) = (σ.toSym : Sym ℤ).pull (periodic L U) := by
  funext e
  obtain ⟨y, i⟩ := e
  simp only [periodic, Sym.pull, projLink, Lib.LatticeSym.applyLink_gen]
  by_cases h : σ.2 (σ.1 i) = true
  · simp only [h, if_true, Bool.false_eq_true, if_false, proj_sub_unit, Lib.LatticeSym.proj_ap]
  · simp only [h, Bool.false_eq_true, if_false, if_true, Lib.LatticeSym.proj_ap]

theorem pull_one (σ : PointSym) : (σ.toSym : Sym ℤ).pull (1 : Field ℤ (SU N)) = 1 := by
  funext e
  simp [Sym.pull]

theorem pull_cut (σ : PointSym) (P : Field ℤ (SU N)) (E : Finset (Link ℤ)) :
    (σ.toSym : Sym ℤ).pull (cut P E) =
      cut ((σ.toSym : Sym ℤ).pull P) (E.image (Lib.LatticeSym.linkMap (inversePointSym σ))) := by
  funext e
  have hmem : e ∈ E.image (Lib.LatticeSym.linkMap (inversePointSym σ)) ↔ Lib.LatticeSym.linkMap σ e ∈ E := by
    constructor
    · intro hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
      rwa [Lib.LatticeSym.lk_lk_inv]
    · intro h
      exact Finset.mem_image.2 ⟨Lib.LatticeSym.linkMap σ e, h, Lib.LatticeSym.lk_inv_lk σ e⟩
  have e1 : ((σ.toSym : Sym ℤ).applyLink e).1 = Lib.LatticeSym.linkMap σ e := rfl
  simp only [Sym.pull, cut, hmem, e1]
  split_ifs <;> simp

theorem ap_coord (σ : PointSym) (x : Pt ℤ) (k : Dir) :
    Lib.LatticeSym.ap σ x k = x (σ.1.symm k) ∨ Lib.LatticeSym.ap σ x k = -x (σ.1.symm k) := by
  rw [Lib.LatticeSym.ap_def]
  split_ifs
  · right; ring
  · left; ring

theorem lk_coord (σ : PointSym) (x : Pt ℤ) (i : Dir) (k : Dir) :
    (Lib.LatticeSym.linkMap σ (x, i)).1 k = Lib.LatticeSym.ap σ x k ∨ (Lib.LatticeSym.linkMap σ (x, i)).1 k = Lib.LatticeSym.ap σ x k - 1 := by
  rw [Lib.LatticeSym.lk_def]
  split_ifs
  · simp only [Pi.sub_apply, unit, Pi.single_apply]
    split_ifs
    · right; rfl
    · left; ring
  · left; rfl

theorem mem_cubeP {k : ℕ} {L : ℕ+} {x : Pt ℤ} :
    x ∈ cubeP k L ↔ ∀ i, -((k : ℤ) * L) ≤ x i ∧ x i < k * L := by
  simp [cubeP]

theorem card_layer_le (k : ℕ) (hk : 1 ≤ k) (L : ℕ+) (d : ℕ) :
    ((Lib.Misc.cubeI ((k : ℤ) * L + 2 + d) \ Lib.Misc.cubeI ((k : ℤ) * L - 2 - d)).card : ℝ) ≤
      (k : ℝ) ^ 3 * (16 * (2 * (L : ℝ) + 5 + 2 * d) ^ 4) := by
  have h := card_sdiff_cubeI (R0 := (k : ℤ) * L - 2 - d) (R1 := (k : ℤ) * L + 2 + d) (by omega) (by positivity)
  refine h.trans ?_
  push_cast
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast L.pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set a : ℝ := 2 * (L : ℝ) + 5 + 2 * d
  have ha : 0 ≤ a := by positivity
  have h1 : 2 * ((k : ℝ) * L + 2 + d) + 1 ≤ k * a := by
    simp only [a]
    nlinarith
  have h1' : 0 ≤ 2 * ((k : ℝ) * L + 2 + d) + 1 := by positivity
  have h2 : (2 * ((k : ℝ) * L + 2 + d) + 1) ^ 3 ≤ (k * a) ^ 3 := pow_le_pow_left₀ h1' h1 3
  have h3 : 2 * ((k : ℝ) * L + 2 + d - ((k : ℝ) * L - 2 - d)) ≤ 4 * a := by
    simp only [a]
    nlinarith
  have h4 : 0 ≤ 2 * ((k : ℝ) * L + 2 + d - ((k : ℝ) * L - 2 - d)) := by nlinarith
  calc 4 * (2 * ((k : ℝ) * L + 2 + d) + 1) ^ 3 * (2 * ((k : ℝ) * L + 2 + d - ((k : ℝ) * L - 2 - d)))
      ≤ 4 * (k * a) ^ 3 * (4 * a) := by
        gcongr
    _ = (k : ℝ) ^ 3 * (16 * a ^ 4) := by ring

/-- **`W^Λ(U^σ) = W^Λ(U)`** for a point symmetry `σ`. -/
theorem onTorus_pull (W : LocalAction N c Cj) {L : ℕ+} (σ : PointSym) (U : Field (Torus L) (SU N)) :
    W.onTorus ((σ.toSym : Sym (Torus L)).pull U) = W.onTorus U := by
  set U' := (σ.toSym : Sym (Torus L)).pull U
  set m : Finset (Link ℤ) → ℝ := fun X => (cNorm (W.a X) X 0).toReal
  have hm0 : ∀ X, 0 ≤ m X := fun X => ENNReal.toReal_nonneg
  set g : Finset (Link ℤ) → ℝ := fun X => 2 * m X * (16 * (2 * (L : ℝ) + 5 + 2 * dOrigin X) ^ 4)
  have hg : Summable g := by
    refine Summable.of_nonneg_of_le (fun X => by have := hm0 X; positivity) (fun X => ?_)
      ((summable_d_pow W.toLocalTerms 4).mul_left (32 * (2 * (L : ℝ) + 5) ^ 4))
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ dOrigin X := Nat.cast_nonneg _
    have h1 : 2 * (L : ℝ) + 5 + 2 * dOrigin X ≤ (2 * L + 5) * ((dOrigin X : ℝ) + 1) := by nlinarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    have h0 := hm0 X
    simp only [g, m] at h0 ⊢
    rw [mul_pow] at h2
    nlinarith
  set A := ∑' X, g X
  have hA0 : 0 ≤ A := tsum_nonneg fun X => by have := hm0 X; positivity
  have hkey : ∀ k : ℕ, 1 ≤ k → (2 * (k : ℝ)) ^ 4 * |W.onTorus U' - W.onTorus U| ≤ 2 * ((k : ℝ) ^ 3 * A) := by
    intro k hk
    set E : Finset (Link ℤ) := cubeP k L ×ˢ (Finset.univ : Finset Dir)
    set E' := E.image (Lib.LatticeSym.linkMap (inversePointSym σ))
    have hmemE : ∀ x i, (x, i) ∈ E ↔ x ∈ cubeP k L := fun x i => by simp [E]
    have hmemE' : ∀ x i, (x, i) ∈ E' ↔ (Lib.LatticeSym.linkMap σ (x, i)).1 ∈ cubeP k L := by
      intro x i
      rw [← hmemE _ (Lib.LatticeSym.linkMap σ (x, i)).2]
      constructor
      · intro hx
        obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 hx
        rw [← hfe, Lib.LatticeSym.lk_lk_inv]
        exact hf
      · intro h
        exact Finset.mem_image.2 ⟨Lib.LatticeSym.linkMap σ (x, i), h, Lib.LatticeSym.lk_inv_lk σ _⟩
    have hR : (0 : ℤ) ≤ k * L := by positivity
    have hin : ∀ x ∈ Lib.Misc.cubeI ((k : ℤ) * L - 2), x ∈ cubeP k L := by
      intro x hx
      rw [mem_cubeI] at hx
      rw [mem_cubeP]
      intro i
      have := hx i
      omega
    have hout : ∀ x, x ∉ Lib.Misc.cubeI ((k : ℤ) * L + 2) → x ∉ cubeP k L := by
      intro x hx hx'
      obtain ⟨i, hi⟩ := not_mem_cubeI.1 hx
      have := (mem_cubeP.1 hx') i
      omega
    have est1 := box_estimate W U k E ((k : ℤ) * L) 2 (by norm_num) hR
      (fun x hx => ⟨hin x hx, fun i => (hmemE x i).2 (hin x hx)⟩)
      (fun x hx => ⟨hout x hx, fun i h => hout x hx ((hmemE x i).1 h)⟩)
    have est2 := box_estimate W U' k E' ((k : ℤ) * L) 2 (by norm_num) hR
      (fun x hx => ⟨hin x hx, fun i => by
        rw [hmemE']
        rw [mem_cubeI] at hx
        rw [mem_cubeP]
        intro j
        have h1 := hx (σ.1.symm j)
        rcases lk_coord σ x i j with h2 | h2 <;> rcases ap_coord σ x j with h3 | h3 <;> rw [h2] <;>
          rw [h3] <;> omega⟩)
      (fun x hx => ⟨hout x hx, fun i h => by
        rw [hmemE'] at h
        obtain ⟨j, hj⟩ := not_mem_cubeI.1 hx
        have h1 := (mem_cubeP.1 h) (σ.1 j)
        have e : σ.1.symm (σ.1 j) = j := σ.1.symm_apply_apply j
        rcases lk_coord σ x i (σ.1 j) with h2 | h2 <;> rcases ap_coord σ x (σ.1 j) with h3 | h3 <;>
          rw [h2] at h1 <;> rw [h3, e] at h1 <;> omega⟩)
    have hD : W.diff 1 (cut (periodic L U') E') = W.diff 1 (cut (periodic L U) E) := by
      rw [periodic_pull, ← pull_cut, ← W.symm (σ.toSym : Sym ℤ) 1 _ (finDiff_cut _ _), pull_one]
    rw [hD] at est2
    have hB : ∀ X, 2 * (cNorm (W.a X) X 0).toReal *
        ((Lib.Misc.cubeI ((k : ℤ) * L + 2 + dOrigin X) \ Lib.Misc.cubeI ((k : ℤ) * L - 2 - dOrigin X)).card : ℝ) ≤
        (k : ℝ) ^ 3 * g X := by
      intro X
      have := card_layer_le k hk L (dOrigin X)
      have h0 := hm0 X
      simp only [g, m] at h0 ⊢
      calc 2 * (cNorm (W.a X) X 0).toReal *
            ((Lib.Misc.cubeI ((k : ℤ) * L + 2 + dOrigin X) \ Lib.Misc.cubeI ((k : ℤ) * L - 2 - dOrigin X)).card : ℝ)
          ≤ 2 * (cNorm (W.a X) X 0).toReal * ((k : ℝ) ^ 3 * (16 * (2 * (L : ℝ) + 5 + 2 * dOrigin X) ^ 4)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have hsumL : Summable fun X => 2 * (cNorm (W.a X) X 0).toReal *
        ((Lib.Misc.cubeI ((k : ℤ) * L + 2 + dOrigin X) \ Lib.Misc.cubeI ((k : ℤ) * L - 2 - dOrigin X)).card : ℝ) :=
      Summable.of_nonneg_of_le (fun X => by have := hm0 X; positivity) hB (hg.mul_left _)
    have hT : ∑' X, 2 * (cNorm (W.a X) X 0).toReal *
        ((Lib.Misc.cubeI ((k : ℤ) * L + 2 + dOrigin X) \ Lib.Misc.cubeI ((k : ℤ) * L - 2 - dOrigin X)).card : ℝ) ≤
        (k : ℝ) ^ 3 * A := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum hB hsumL (hg.mul_left _)
    have e1 := est1.trans hT
    have e2 := est2.trans hT
    have hq : (2 * (k : ℝ)) ^ 4 * |W.onTorus U' - W.onTorus U| =
        |(2 * (k : ℝ)) ^ 4 * W.onTorus U' - (2 * (k : ℝ)) ^ 4 * W.onTorus U| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (2 * (k : ℝ)) ^ 4 by positivity)]
    rw [hq]
    have h1 := abs_le.1 e1
    have h2 := abs_le.1 e2
    rw [abs_le]
    constructor <;> linarith
  by_contra hne
  have hpos : 0 < |W.onTorus U' - W.onTorus U| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (A / (8 * |W.onTorus U' - W.onTorus U|))
  have h := hkey (n + 1) (by omega)
  set Δ := |W.onTorus U' - W.onTorus U|
  have hn' : A < 8 * Δ * ((n : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith
  push_cast at h
  have hk3 : 0 < ((n : ℝ) + 1) ^ 3 := by positivity
  nlinarith [hk3]

end YMFlow.M2.Proofs.Output
