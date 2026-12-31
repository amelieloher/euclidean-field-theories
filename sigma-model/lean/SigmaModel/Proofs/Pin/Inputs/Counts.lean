module

public import SigmaModel.Proofs.Pin.Inputs.RangeGeometry
public import SigmaModel.Proofs.Pin.Inputs.RangeRecursion

/-! Site and partner counts for the primitive mixed norms (L4699–L4702).
The bounds use quotient balls, so they also apply to a square filling the period. -/

public section

namespace SigmaModel.PinInputs

open Tools LiftInitial

/-- A finite set in a Euclidean quotient ball has quadratic cardinality. -/
theorem ball_card_le {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (o : G) (F : Finset G) (D : ℝ) (hD : 0 ≤ D)
    (hF : ∀ x ∈ F, T.dist o x ≤ D) : (F.card : ℝ) ≤ (4*D+3)^2 := by
  classical
  let r := ⌈2*D⌉₊
  have hsub : F ⊆ Finset.univ.filter (fun x => T.graphDist o x ≤ r) := by
    intro x hx
    have hd : (T.graphDist o x : ℝ) ≤ 2*D :=
      (graphDist_le_two_dist T o x).trans (by linarith [hF x hx])
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      exact_mod_cast hd.trans (Nat.le_ceil (2*D))⟩
  have hcard := (Finset.card_le_card hsub).trans (graphBall_card_le T o r)
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*D)).le
  have hh : (F.card : ℝ) ≤ (2*(r:ℝ)+1)^2 := by exact_mod_cast hcard
  refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  dsimp [r]
  linarith

private theorem square_dist {G : Type} [AddCommGroup G] (T : Periods G)
    (o z : Lattice) {L j : ℕ} (hL : 0 < L)
    (hz : ∀ a : Fin 2, o a ≤ z a ∧ z a < o a + (L:ℤ)^j) :
    T.dist (T.proj o) (T.proj z) ≤ 2*(L:ℝ)^j := by
  have hdist := ObsTorus.dist_le T (z := z-o) (by rw [map_sub])
  apply hdist.trans
  have h (a : Fin 2) : 0 ≤ (z a : ℝ) - o a ∧
      (z a : ℝ)-o a ≤ (L:ℝ)^j := by
    constructor
    · exact sub_nonneg.mpr (by exact_mod_cast (hz a).1)
    · have he : z a - o a ≤ (L:ℤ)^j := by linarith [(hz a).2]
      exact_mod_cast he
  have hpow := fun a => pow_le_pow_left₀ (h a).1 (h a).2 2
  have he : 0 ≤ (L:ℝ)^j := by positivity
  unfold euclNorm
  simp only [Pi.sub_apply, Int.cast_sub]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith [hpow 0, hpow 1]

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}

theorem collar_site_count (H : KernelData R X k φ ρ H₀)
    (hL : 2 ≤ L) {j i : ℕ} (hij : i ≤ j) (hi : i ≤ J)
    {S : Set (X.Grp k)} (hSquare : PinInSquare X R k j S)
    (r : ℝ) (hr : r ≤ (L:ℝ)^j) :
    ∃ F : Finset (X.Grp i),
      (↑F : Set (X.Grp i)) = X.pinInside R.grid i (X.pinNear R.grid k S r) ∧
      (F.card : ℝ) ≤ 529 * ((L:ℝ)^j / (L:ℝ)^i)^2 := by
  classical
  let F := Finset.univ.filter fun x : X.Grp i =>
    x ∈ X.pinInside R.grid i (X.pinNear R.grid k S r)
  refine ⟨F,by ext x; simp [F],?_⟩
  obtain ⟨o,ho⟩ := hSquare
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hcomp : X.IsCompatible g J := by
    dsimp [g]
    rw [← H.grid_eq]
    exact H.compatible
  let a := ancestor0 X g i ((X.per 0).proj o)
  let Rj := (L:ℝ)^j / (L:ℝ)^i
  have hRj : 1 ≤ Rj := by
    apply (one_le_div (by positivity)).mpr
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hij
  have hnear (x : X.Grp i) (hx : x ∈ F) : (X.per i).dist a x ≤ 5*Rj := by
    obtain ⟨z,hz⟩ := ancestor_surjective (φ := φ) (by omega : 0 < L) hcomp i hi x
    have hx' : x ∈ X.pinInside R.grid i (X.pinNear R.grid k S r) :=
      (Finset.mem_filter.mp hx).2
    have hz' : z ∈ X.pinDescendants R.grid i {x} := by
      rw [H.grid_eq]
      exact (mem_descendants_iff (φ := φ) i {x} z).mpr hz
    obtain ⟨y,hy,hdy⟩ := hx' hz'
    obtain ⟨w,hw,he⟩ := ho hy
    have hd := square_dist (X.per 0) o w (by omega : 0 < L) hw
    rw [he] at hd
    have ht := dist_triangle (X.per 0) ((X.per 0).proj o) y z
    rw [dist_symm (X.per 0) y z] at ht
    have ha := ancestor_dist (φ := φ) (by omega : 0 < L) hcomp i hi ((X.per 0).proj o) z
    rw [hz] at ha
    change (L:ℝ)^i * (X.per i).dist a x ≤ _ at ha
    have hdiv := (le_div_iff₀ (by positivity : 0 < (L:ℝ)^i)).mpr (by
      linarith only [ha,ht,hd,hdy,hr] :
        (X.per i).dist a x * (L:ℝ)^i ≤ 3*(L:ℝ)^j + 2*(L:ℝ)^i)
    rw [add_div, mul_div_assoc, mul_div_assoc, div_self (by positivity), mul_one] at hdiv
    dsimp [Rj] at hRj ⊢
    linarith
  have hcard := ball_card_le (X.per i) a F (5*Rj) (by positivity) hnear
  calc
    _ ≤ (4*(5*Rj)+3)^2 := hcard
    _ ≤ (23*Rj)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by dsimp [Rj]; ring

theorem partner_count (H : KernelData R X k φ ρ H₀) {i : Fin J} (hi : i.val < k.val)
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) :
    ∃ G : X.Grp i → Finset (X.Grp i),
      (∀ x, ((G x).card : ℝ) ≤ 49 * Real.log (R.lift i).strength^26) ∧
      ∀ x y, y ∉ G x → ∀ q a b, R.tensor X k A i q (x,a) (y,b) = 0 := by
  classical
  let s := Real.log (R.lift i).strength
  let G := fun x : X.Grp i => Finset.univ.filter fun y => (X.per i).dist x y ≤ s^13
  have hs : 1 ≤ s := by
    dsimp [s]
    exact (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) :
      (1:ℝ) ≤ L).trans (H.log_large i hi)
  refine ⟨G,?_ ,?_⟩
  · intro x
    have h := ball_card_le (X.per i) x (G x) (s^13) (by positivity)
      (fun y hy => (Finset.mem_filter.mp hy).2)
    have hs13 := one_le_pow₀ hs (n := 13)
    calc
      _ ≤ (4*s^13+3)^2 := h
      _ ≤ (7*s^13)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by dsimp [s]; ring
  · intro x y hy q a b
    have hfar : s^13 < (X.per i).dist x y := lt_of_not_ge fun h =>
      hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact pinLocal_range (H.patch i hi) _ _ _ _ (x,a) (y,b) hfar

end SigmaModel.PinInputs
