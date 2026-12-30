/-
  MOQLSTheorems.lean  (Init only, no Mathlib)

  Scaled integer model: a unit vector v of Q^n with denominator 5 is stored as 5 v : Nat -> Int,
  so <u|v> = 0 iff dot = 0, a unit vector has dot = 25, and 0 < |dot| < 25 is a non-0/1 overlap.

  Part 0  finite dot product and tensor factorisation
  Part 1  Theorem B: simultaneous multi-square switching criterion (iff), lines, transversals, nonclassicality
  Part 2  Theorem A: twisted product, t squares of order q*m, common transversal, q*(m+2) distinct rays
-/
namespace MOQLS

/-! ## Part 0 -/

def dot : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | n+1, u, v => dot n u v + u n * v n

def e (y : Nat) : Nat → Int := fun i => if i = y then 1 else 0

/-- p e_x + r e_y -/
def comb (p : Int) (x : Nat) (r : Int) (y : Nat) : Nat → Int := fun i => p * e x i + r * e y i

theorem dot_comb_left (n : Nat) (p r : Int) (x y : Nat) (v : Nat → Int) :
    dot n (comb p x r y) v = p * dot n (e x) v + r * dot n (e y) v := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot, ih, comb]; grind

theorem dot_comb_right (n : Nat) (p r : Int) (x y : Nat) (v : Nat → Int) :
    dot n v (comb p x r y) = p * dot n v (e x) + r * dot n v (e y) := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot, ih, comb]; grind

theorem dot_e_big (n x : Nat) (v : Nat → Int) (h : n ≤ x) : dot n (e x) v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : n ≠ x := by omega
    simp [dot, ih (by omega), e, h1]

theorem dot_e (n x : Nat) (v : Nat → Int) (h : x < n) : dot n (e x) v = v x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hx : x = n
    · subst hx; simp [dot, dot_e_big, e]
    · have h1 : n ≠ x := fun h => hx h.symm
      simp [dot, ih (by omega), e, h1]

theorem dot_e_e (n x y : Nat) (h : x < n) : dot n (e x) (e y) = if x = y then 1 else 0 := by
  rw [dot_e n x _ h]; rfl

/-! ## Part 1: Theorem B -/

/-- The entry vector (times 5) for classical symbol y and switch bit s, for the symbol pair a, b:
    s = true replaces e_a, e_b by (3 e_a + 4 e_b)/5, (-4 e_a + 3 e_b)/5. -/
def rvec (a b : Nat) (s : Bool) (y : Nat) : Nat → Int :=
  if s = true ∧ y = a then comb 3 a 4 b
  else if s = true ∧ y = b then comb (-4) a 3 b
  else comb 5 y 0 y

/-- Exact support of the Gram matrix of a switched square. -/
def Clash (a b : Nat) (s s' : Bool) (y z : Nat) : Prop :=
  y = z ∨ (s ≠ s' ∧ ((y = a ∧ z = b) ∨ (y = b ∧ z = a)))

theorem rvec_dot_zero (n a b : Nat) (hab : a ≠ b) (ha : a < n) (hb : b < n)
    (s s' : Bool) (y z : Nat) (hy : y < n) (_hz : z < n) :
    dot n (rvec a b s y) (rvec a b s' z) = 0 ↔ ¬ Clash a b s s' y z := by
  unfold rvec Clash
  cases s <;> cases s' <;> simp <;> (repeat' split) <;>
    simp only [dot_comb_left, dot_comb_right, dot_e_e n _ _ ha, dot_e_e n _ _ hb,
      dot_e_e n _ _ hy] <;> grind

theorem rvec_norm (n a b : Nat) (hab : a ≠ b) (ha : a < n) (hb : b < n)
    (s : Bool) (y : Nat) (hy : y < n) :
    dot n (rvec a b s y) (rvec a b s y) = 25 := by
  unfold rvec
  cases s <;> simp <;> (repeat' split) <;>
    simp only [dot_comb_left, dot_comb_right, dot_e_e n _ _ ha, dot_e_e n _ _ hb,
      dot_e_e n _ _ hy] <;> grind

/-- **Theorem B, pair of squares (iff).** H, K are the symbol maps of two orthogonal classical squares
    on an arbitrary cell type, with switch bits sH, sK on symbol pairs {a,b}, {a',b'}.
    The switched squares are orthogonal iff
    (1) sH agrees on an a-cell and a b-cell sharing a K-symbol,
    (2) sK agrees on an a'-cell and a b'-cell sharing an H-symbol,
    (3) on the 2x2 symbol block, opposite cells agree in sH or agree in sK. -/
theorem switching_pair_iff {Cell : Type} (n a b a' b' : Nat)
    (hab : a ≠ b) (ha : a < n) (hb : b < n) (hab' : a' ≠ b') (ha' : a' < n) (hb' : b' < n)
    (H K : Cell → Nat) (hH : ∀ c, H c < n) (hK : ∀ c, K c < n) (sH sK : Cell → Bool)
    (orth : ∀ c d, H c = H d → K c = K d → c = d) :
    (∀ c d, c ≠ d →
      dot n (rvec a b (sH c) (H c)) (rvec a b (sH d) (H d)) *
      dot n (rvec a' b' (sK c) (K c)) (rvec a' b' (sK d) (K d)) = 0) ↔
    ((∀ c d, K c = K d → H c = a → H d = b → sH c = sH d) ∧
     (∀ c d, H c = H d → K c = a' → K d = b' → sK c = sK d) ∧
     (∀ c d, H c = a → H d = b → ((K c = a' ∧ K d = b') ∨ (K c = b' ∧ K d = a')) →
        sH c = sH d ∨ sK c = sK d)) := by
  have key : ∀ c d,
      dot n (rvec a b (sH c) (H c)) (rvec a b (sH d) (H d)) *
      dot n (rvec a' b' (sK c) (K c)) (rvec a' b' (sK d) (K d)) = 0 ↔
      ¬ (Clash a b (sH c) (sH d) (H c) (H d) ∧ Clash a' b' (sK c) (sK d) (K c) (K d)) := by
    intro c d
    rw [Int.mul_eq_zero, rvec_dot_zero n a b hab ha hb _ _ _ _ (hH c) (hH d),
      rvec_dot_zero n a' b' hab' ha' hb' _ _ _ _ (hK c) (hK d)]
    exact Classical.not_and_iff_not_or_not.symm
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro c d hk hc hd
      have hne : c ≠ d := by intro he; subst he; exact hab (hc.symm.trans hd)
      have := (key c d).1 (h c d hne)
      unfold Clash at this
      grind
    · intro c d hk hc hd
      have hne : c ≠ d := by intro he; subst he; exact hab' (hc.symm.trans hd)
      have := (key c d).1 (h c d hne)
      unfold Clash at this
      grind
    · intro c d hc hd hk
      have hne : c ≠ d := by intro he; subst he; exact hab (hc.symm.trans hd)
      have := (key c d).1 (h c d hne)
      unfold Clash at this
      grind
  · rintro ⟨h1, h2, h3⟩ c d hne
    rw [key c d]
    rintro ⟨x, y⟩
    unfold Clash at x y
    rcases x with x | ⟨x0, x⟩ <;> rcases y with y | ⟨y0, y⟩
    · exact hne (orth c d x y)
    · rcases y with ⟨y1, y2⟩ | ⟨y1, y2⟩
      · exact y0 (h2 c d x y1 y2)
      · exact y0 (h2 d c x.symm y2 y1).symm
    · rcases x with ⟨x1, x2⟩ | ⟨x1, x2⟩
      · exact x0 (h1 c d y x1 x2)
      · exact x0 (h1 d c y.symm x2 x1).symm
    · rcases x with ⟨x1, x2⟩ | ⟨x1, x2⟩
      · rcases h3 c d x1 x2 y with h | h
        · exact x0 h
        · exact y0 h
      · have y' : (K d = a' ∧ K c = b') ∨ (K d = b' ∧ K c = a') := by grind
        rcases h3 d c x2 x1 y' with h | h
        · exact x0 h.symm
        · exact y0 h.symm

/-- **Theorem B, lines (iff).** L is any relation "c, d lie on a common line" (same row, same column,
    or both on the main diagonal / a transversal) on which classical symbols are distinct.
    Every line stays an orthonormal basis iff the switch bit agrees on its a-cell and its b-cell. -/
theorem switching_line_iff {Cell : Type} (n a b : Nat)
    (hab : a ≠ b) (ha : a < n) (hb : b < n)
    (H : Cell → Nat) (hH : ∀ c, H c < n) (sH : Cell → Bool) (L : Cell → Cell → Prop)
    (Lsymm : ∀ c d, L c d → L d c)
    (latin : ∀ c d, L c d → H c = H d → c = d) :
    (∀ c d, c ≠ d → L c d → dot n (rvec a b (sH c) (H c)) (rvec a b (sH d) (H d)) = 0) ↔
    (∀ c d, L c d → H c = a → H d = b → sH c = sH d) := by
  constructor
  · intro h c d hl hc hd
    have hne : c ≠ d := by intro he; subst he; exact hab (hc.symm.trans hd)
    have := (rvec_dot_zero n a b hab ha hb _ _ _ _ (hH c) (hH d)).1 (h c d hne hl)
    unfold Clash at this
    grind
  · intro h c d hne hl
    rw [rvec_dot_zero n a b hab ha hb _ _ _ _ (hH c) (hH d)]
    unfold Clash
    rintro (x | ⟨x0, ⟨x1, x2⟩ | ⟨x1, x2⟩⟩)
    · exact hne (latin c d hl x)
    · exact x0 (h c d hl x1 x2)
    · exact x0 (h d c (Lsymm c d hl) x2 x1).symm

/-- Any line on which the switched entries are orthonormal already had distinct classical symbols,
    so a common transversal is forced by idempotency. -/
theorem line_forces_latin (n a b : Nat) (hab : a ≠ b) (ha : a < n) (hb : b < n)
    (s s' : Bool) (y z : Nat) (hy : y < n) (hz : z < n)
    (h : dot n (rvec a b s y) (rvec a b s' z) = 0) : y ≠ z := by
  intro he
  exact (rvec_dot_zero n a b hab ha hb s s' y z hy hz).1 h (Or.inl he)

/-- **Nonclassicality certificate.** A switched and an unswitched cell with the same symbol a have
    scaled overlap 15 = 25 * (3/5), so the squared overlap is 9/25. -/
theorem switching_nonclassical (n a b : Nat) (hab : a ≠ b) (ha : a < n) :
    dot n (rvec a b true a) (rvec a b false a) = 15 := by
  have h1 : rvec a b true a = comb 3 a 4 b := by simp [rvec]
  have h2 : rvec a b false a = comb 5 a 0 a := by simp [rvec]
  rw [h1, h2, dot_comb_left, dot_comb_right, dot_comb_right, dot_e_e n _ _ ha]
  by_cases hb : b < n
  · rw [dot_e_e n _ _ hb]; grind
  · rw [dot_e_big n b _ (by omega)]; simp

/-! ## Part 2: Theorem A -/

/-- scaled inner product on Q^q tensor Q^m -/
def dot2 (q m : Nat) (u v : Nat → Nat → Int) : Int :=
  dot q (fun x => dot m (u x) (v x)) (fun _ => 1)

theorem dot_smul (m : Nat) (p r : Int) (u v : Nat → Int) :
    dot m (fun i => p * u i) (fun i => r * v i) = p * r * dot m u v := by
  induction m with
  | zero => simp [dot]
  | succ m ih => simp only [dot, ih]; grind

theorem dot_mul_const (q : Nat) (u v : Nat → Int) (k : Int) :
    dot q (fun x => u x * v x * k) (fun _ => 1) = dot q u v * k := by
  induction q with
  | zero => simp [dot]
  | succ q ih => simp only [dot, ih]; grind

/-- tensor factorisation of the inner product -/
theorem dot2_tensor (q m : Nat) (u v : Nat → Int) (w z : Nat → Int) :
    dot2 q m (fun x y => u x * w y) (fun x y => v x * z y) = dot q u v * dot m w z := by
  unfold dot2
  simp only [dot_smul]
  exact dot_mul_const q u v _

/-- the transposition exchanging x and r -/
def swap (x r y : Nat) : Nat := if y = x then r else if y = r then x else y

theorem swap_self (x r : Nat) : swap x r x = r := by simp [swap]
theorem swap_lt (m x r y : Nat) (hx : x < m) (hr : r < m) (hy : y < m) : swap x r y < m := by
  unfold swap; grind
theorem swap_inj (x r y z : Nat) (h : swap x r y = swap x r z) : y = z := by
  unfold swap at h; grind
theorem swap_swap (x r y : Nat) : swap x r (swap x r y) = y := by unfold swap; grind

/-- Inner unitary applied to e_y: on an outer cell of index p = A0(i,j) < m a transposition moving
    x = C(p,p) to p; on every other outer cell the 3-4-5 rotation in the plane of e_0, e_1. -/
def inner (m p x y : Nat) : Nat → Int :=
  if p < m then rvec 0 1 false (swap x p y) else rvec 0 1 true y

theorem inner_dot (m p x y z : Nat) (hm : 2 ≤ m) (hx : x < m) (hy : y < m) (hz : z < m) :
    dot m (inner m p x y) (inner m p x z) = if y = z then 25 else 0 := by
  unfold inner
  by_cases hp : p < m
  · simp only [hp, ite_true]
    by_cases h : y = z
    · subst h
      simp [rvec_norm m 0 1 (by decide) (by omega) (by omega) false _ (swap_lt m x p y hx hp hy)]
    · have h2 : swap x p y ≠ swap x p z := fun he => h (swap_inj x p y z he)
      simp only [h, ite_false]
      rw [rvec_dot_zero m 0 1 (by decide) (by omega) (by omega) _ _ _ _
        (swap_lt m x p y hx hp hy) (swap_lt m x p z hx hp hz)]
      unfold Clash; grind
  · simp only [hp, ite_false]
    by_cases h : y = z
    · subst h; simp [rvec_norm m 0 1 (by decide) (by omega) (by omega) true y hy]
    · simp only [h, ite_false]
      rw [rvec_dot_zero m 0 1 (by decide) (by omega) (by omega) _ _ _ _ hy hz]
      unfold Clash; grind

/-- A cell of the product square: outer (i,j), inner (k,l); row (i,k), column (j,l). -/
structure PCell where
  i : Nat
  j : Nat
  k : Nat
  l : Nat

def PCell.ok (q m : Nat) (c : PCell) : Prop := c.i < q ∧ c.j < q ∧ c.k < m ∧ c.l < m

/-- Data: outer squares A 0, ..., A t (A 0 indexes the used lines), inner squares C 1, ..., C t. -/
structure Data (q m t : Nat) (A C : Nat → Nat → Nat → Nat) : Prop where
  hm : 2 ≤ m
  hqm : m < q
  Alt : ∀ h i j, h ≤ t → i < q → j < q → A h i j < q
  Clt : ∀ h k l, 1 ≤ h → h ≤ t → k < m → l < m → C h k l < m
  Arow : ∀ h i j j', h ≤ t → i < q → j < q → j' < q → A h i j = A h i j' → j = j'
  Acol : ∀ h i i' j, h ≤ t → i < q → i' < q → j < q → A h i j = A h i' j → i = i'
  Crow : ∀ h k l l', 1 ≤ h → h ≤ t → k < m → l < m → l' < m → C h k l = C h k l' → l = l'
  Ccol : ∀ h k k' l, 1 ≤ h → h ≤ t → k < m → k' < m → l < m → C h k l = C h k' l → k = k'
  Aorth : ∀ h h' i j i' j', h ≤ t → h' ≤ t → h ≠ h' → i < q → j < q → i' < q → j' < q →
    A h i j = A h i' j' → A h' i j = A h' i' j' → i = i' ∧ j = j'
  Asurj : ∀ h h' a a', h ≤ t → h' ≤ t → h ≠ h' → a < q → a' < q →
    ∃ i j, i < q ∧ j < q ∧ A h i j = a ∧ A h' i j = a'
  Corth : ∀ h h' k l k' l', 1 ≤ h → h ≤ t → 1 ≤ h' → h' ≤ t → h ≠ h' →
    k < m → l < m → k' < m → l' < m →
    C h k l = C h k' l' → C h' k l = C h' k' l' → k = k' ∧ l = l'
  Csurj : ∀ h k y, 1 ≤ h → h ≤ t → k < m → y < m → ∃ l, l < m ∧ C h k l = y

/-- entry (times 5) of square h of the twisted product -/
def Psi (m : Nat) (A C : Nat → Nat → Nat → Nat) (h : Nat) (c : PCell) : Nat → Nat → Int :=
  fun x y => e (A h c.i c.j) x *
    inner m (A 0 c.i c.j) (C h (A 0 c.i c.j) (A 0 c.i c.j)) (C h c.k c.l) y

section
variable {q m t : Nat} {A C : Nat → Nat → Nat → Nat}

theorem Psi_dot (D : Data q m t A C) (h : Nat) (ht : h ≤ t) (c d : PCell) (hc : c.ok q m) :
    dot2 q m (Psi m A C h c) (Psi m A C h d) =
      (if A h c.i c.j = A h d.i d.j then 1 else 0) *
      dot m (inner m (A 0 c.i c.j) (C h (A 0 c.i c.j) (A 0 c.i c.j)) (C h c.k c.l))
            (inner m (A 0 d.i d.j) (C h (A 0 d.i d.j) (A 0 d.i d.j)) (C h d.k d.l)) := by
  unfold Psi
  rw [dot2_tensor, dot_e_e _ _ _ (D.Alt h _ _ ht hc.1 hc.2.1)]

/-- inside one outer cell the twist cancels -/
theorem inner_same (D : Data q m t A C) (h p y z : Nat) (h1 : 1 ≤ h) (ht : h ≤ t)
    (hy : y < m) (hz : z < m) :
    dot m (inner m p (C h p p) y) (inner m p (C h p p) z) = if y = z then 25 else 0 := by
  by_cases hp : p < m
  · exact inner_dot m p _ y z D.hm (D.Clt h p p h1 ht hp hp) hy hz
  · have : inner m p (C h p p) = inner m p 0 := by funext y; unfold inner; simp [hp]
    rw [this]; exact inner_dot m p 0 y z D.hm (by have := D.hm; omega) hy hz

/-- unit vectors -/
theorem A_norm (D : Data q m t A C) (h : Nat) (h1 : 1 ≤ h) (ht : h ≤ t) (c : PCell) (hc : c.ok q m) :
    dot2 q m (Psi m A C h c) (Psi m A C h c) = 25 := by
  rw [Psi_dot D h ht c c hc, inner_same D h _ _ _ h1 ht (D.Clt h _ _ h1 ht hc.2.2.1 hc.2.2.2)
    (D.Clt h _ _ h1 ht hc.2.2.1 hc.2.2.2)]
  simp

/-- each row of each square is orthonormal -/
theorem A_row (D : Data q m t A C) (h : Nat) (h1 : 1 ≤ h) (ht : h ≤ t) (c d : PCell)
    (hc : c.ok q m) (hd : d.ok q m) (hi : c.i = d.i) (hk : c.k = d.k)
    (hne : ¬ (c.j = d.j ∧ c.l = d.l)) :
    dot2 q m (Psi m A C h c) (Psi m A C h d) = 0 := by
  rw [Psi_dot D h ht c d hc]
  by_cases hA : A h c.i c.j = A h d.i d.j
  · have hj : c.j = d.j := D.Arow h c.i c.j d.j ht hc.1 hc.2.1 hd.2.1 (by rw [hA, hi])
    rw [← hi, ← hj, inner_same D h _ _ _ h1 ht (D.Clt h _ _ h1 ht hc.2.2.1 hc.2.2.2)
      (D.Clt h _ _ h1 ht hd.2.2.1 hd.2.2.2)]
    have : C h c.k c.l ≠ C h d.k d.l := by
      intro he; rw [← hk] at he
      exact hne ⟨hj, D.Crow h c.k c.l d.l h1 ht hc.2.2.1 hc.2.2.2 hd.2.2.2 he⟩
    simp [this]
  · simp [hA]

/-- each column of each square is orthonormal -/
theorem A_col (D : Data q m t A C) (h : Nat) (h1 : 1 ≤ h) (ht : h ≤ t) (c d : PCell)
    (hc : c.ok q m) (hd : d.ok q m) (hj : c.j = d.j) (hl : c.l = d.l)
    (hne : ¬ (c.i = d.i ∧ c.k = d.k)) :
    dot2 q m (Psi m A C h c) (Psi m A C h d) = 0 := by
  rw [Psi_dot D h ht c d hc]
  by_cases hA : A h c.i c.j = A h d.i d.j
  · have hi : c.i = d.i := D.Acol h c.i d.i c.j ht hc.1 hd.1 hc.2.1 (by rw [hA, hj])
    rw [← hi, ← hj, inner_same D h _ _ _ h1 ht (D.Clt h _ _ h1 ht hc.2.2.1 hc.2.2.2)
      (D.Clt h _ _ h1 ht hd.2.2.1 hd.2.2.2)]
    have : C h c.k c.l ≠ C h d.k d.l := by
      intro he; rw [← hl] at he
      exact hne ⟨hi, D.Ccol h c.k d.k c.l h1 ht hc.2.2.1 hd.2.2.1 hc.2.2.2 he⟩
    simp [this]
  · simp [hA]

/-- any two squares are orthogonal -/
theorem A_orth (D : Data q m t A C) (h h' : Nat) (h1 : 1 ≤ h) (ht : h ≤ t) (h1' : 1 ≤ h')
    (ht' : h' ≤ t) (hh : h ≠ h') (c d : PCell) (hc : c.ok q m) (hd : d.ok q m) (hne : c ≠ d) :
    dot2 q m (Psi m A C h c) (Psi m A C h d) * dot2 q m (Psi m A C h' c) (Psi m A C h' d) = 0 := by
  rw [Psi_dot D h ht c d hc, Psi_dot D h' ht' c d hc]
  by_cases hA : A h c.i c.j = A h d.i d.j
  · by_cases hA' : A h' c.i c.j = A h' d.i d.j
    · obtain ⟨hi, hj⟩ := D.Aorth h h' _ _ _ _ ht ht' hh hc.1 hc.2.1 hd.1 hd.2.1 hA hA'
      rw [← hi, ← hj, inner_same D h _ _ _ h1 ht (D.Clt h _ _ h1 ht hc.2.2.1 hc.2.2.2)
        (D.Clt h _ _ h1 ht hd.2.2.1 hd.2.2.2),
        inner_same D h' _ _ _ h1' ht' (D.Clt h' _ _ h1' ht' hc.2.2.1 hc.2.2.2)
        (D.Clt h' _ _ h1' ht' hd.2.2.1 hd.2.2.2)]
      by_cases x : C h c.k c.l = C h d.k d.l
      · by_cases y : C h' c.k c.l = C h' d.k d.l
        · obtain ⟨hk, hl⟩ := D.Corth h h' _ _ _ _ h1 ht h1' ht' hh hc.2.2.1 hc.2.2.2
            hd.2.2.1 hd.2.2.2 x y
          exfalso; apply hne; cases c; cases d; simp_all
        · simp [y]
      · simp [x]
    · simp [hA']
  · simp [hA]

/-- The common transversal: outer cell (i,j) on line r = A0(i,j) < m contributes ((i,r),(j,r)). -/
def OnT (m : Nat) (A : Nat → Nat → Nat → Nat) (c : PCell) : Prop :=
  A 0 c.i c.j < m ∧ c.k = A 0 c.i c.j ∧ c.l = A 0 c.i c.j

/-- one transversal cell in every row (i,k) -/
theorem T_row (D : Data q m t A C) (i k : Nat) (hi : i < q) (hk : k < m)
    (surj : ∃ j, j < q ∧ A 0 i j = k) :
    ∃ c : PCell, c.ok q m ∧ OnT m A c ∧ c.i = i ∧ c.k = k ∧
      ∀ d : PCell, d.ok q m → OnT m A d → d.i = i → d.k = k → d = c := by
  obtain ⟨j, hj, hA⟩ := surj
  refine ⟨⟨i, j, k, k⟩, ⟨hi, hj, hk, hk⟩, ⟨by simp [hA, hk], hA.symm, hA.symm⟩, rfl, rfl, ?_⟩
  intro d hd hT hdi hdk
  obtain ⟨_, h2, h3⟩ := hT
  have : j = d.j := D.Arow 0 i j d.j (by omega) hi hj hd.2.1 (by rw [hA, ← hdi, ← h2, hdk])
  cases d; simp_all

/-- distinct transversal cells lie in distinct columns -/
theorem T_col (D : Data q m t A C) (c d : PCell) (hc : c.ok q m) (hd : d.ok q m)
    (Tc : OnT m A c) (Td : OnT m A d) (hj : c.j = d.j) (hl : c.l = d.l) : c = d := by
  obtain ⟨_, c2, c3⟩ := Tc
  obtain ⟨_, d2, d3⟩ := Td
  have : c.i = d.i := D.Acol 0 c.i d.i c.j (by omega) hc.1 hd.1 hc.2.1 (by rw [← c3, hl, d3, hj])
  cases c; cases d; simp_all

/-- **idempotency**: in every square the transversal entries are pairwise orthogonal -/
theorem A_idempotent (D : Data q m t A C) (h : Nat) (h1 : 1 ≤ h) (ht : h ≤ t) (c d : PCell)
    (hc : c.ok q m) (hd : d.ok q m) (Tc : OnT m A c) (Td : OnT m A d) (hne : c ≠ d) :
    dot2 q m (Psi m A C h c) (Psi m A C h d) = 0 := by
  rw [Psi_dot D h ht c d hc]
  obtain ⟨c1, c2, c3⟩ := Tc
  obtain ⟨d1, d2, d3⟩ := Td
  by_cases hA : A h c.i c.j = A h d.i d.j
  · have h0 : A 0 c.i c.j ≠ A 0 d.i d.j := by
      intro h0
      obtain ⟨hi, hj⟩ := D.Aorth h 0 _ _ _ _ ht (by omega) (by omega) hc.1 hc.2.1 hd.1 hd.2.1 hA h0
      apply hne; cases c; cases d; simp_all
    rw [c2, c3, d2, d3]
    unfold inner
    simp only [c1, d1, ite_true, swap_self]
    have := D.hm
    rw [(rvec_dot_zero m 0 1 (by decide) (by omega) (by omega) false false _ _ c1 d1).2
      (by unfold Clash; grind)]
    simp
  · simp [hA]

/-- **nonclassicality** of every square: overlap 15/25 = 3/5 between two entries; uses m < q -/
theorem A_nonclassical (D : Data q m t A C) (h : Nat) (h1 : 1 ≤ h) (ht : h ≤ t) :
    ∃ c d : PCell, c.ok q m ∧ d.ok q m ∧ dot2 q m (Psi m A C h c) (Psi m A C h d) = 15 := by
  have hm := D.hm
  have hqm := D.hqm
  obtain ⟨i, j, hi, hj, a1, a2⟩ := D.Asurj h 0 0 m ht (by omega) (by omega) (by omega) hqm
  obtain ⟨i', j', hi', hj', b1, b2⟩ := D.Asurj h 0 0 0 ht (by omega) (by omega) (by omega) (by omega)
  obtain ⟨l, hl, cl⟩ := D.Csurj h 0 0 h1 ht (by omega) (by omega)
  obtain ⟨l', hl', cl'⟩ := D.Csurj h 0 (C h 0 0) h1 ht (by omega) (D.Clt h 0 0 h1 ht (by omega) (by omega))
  refine ⟨⟨i, j, 0, l⟩, ⟨i', j', 0, l'⟩, ⟨hi, hj, by simp; omega, hl⟩,
    ⟨hi', hj', by simp; omega, hl'⟩, ?_⟩
  rw [Psi_dot D h ht _ _ ⟨hi, hj, by simp; omega, hl⟩]
  simp only [a1, a2, b1, b2, cl, cl', ite_true]
  unfold inner
  have h0 : (0:Nat) < m := by omega
  simp only [Nat.lt_irrefl, ite_false, h0, ite_true, swap_self]
  rw [switching_nonclassical m 0 1 (by decide) h0]
  rfl

/-- The q(m+2) reference rays of a square: outer symbol a, and inner index y < m (basis ray)
    or y = m, m+1 (the two rotated rays). -/
def ray (m a y : Nat) : Nat → Nat → Int :=
  fun x z => e a x * (if y < m then rvec 0 1 false y else rvec 0 1 true (y - m)) z

/-- the q(m+2) reference rays are pairwise non-parallel (scaled overlap strictly between -25 and 25) -/
theorem rays_distinct (hm : 2 ≤ m) (a b y z : Nat) (ha : a < q)
    (hy : y < m + 2) (hz : z < m + 2) (hne : ¬ (a = b ∧ y = z)) :
    -25 < dot2 q m (ray m a y) (ray m b z) ∧ dot2 q m (ray m a y) (ray m b z) < 25 := by
  unfold ray
  rw [dot2_tensor, dot_e_e _ _ _ ha]
  by_cases hab : a = b
  · have hyz : y ≠ z := fun h => hne ⟨hab, h⟩
    have h0 : (0:Nat) < m := by omega
    have h1 : (1:Nat) < m := by omega
    simp only [hab, ite_true]
    unfold rvec
    by_cases y1 : y < m <;> by_cases z1 : z < m <;> simp only [y1, z1, ite_true, ite_false] <;>
      simp <;> (repeat' split) <;>
      simp only [dot_comb_left, dot_comb_right, dot_e_e m _ _ h0, dot_e_e m _ _ h1] <;>
      (try simp only [dot_e_e m _ _ y1]) <;> grind
  · simp [hab]

/-- every reference ray occurs as an entry of square h -/
theorem rays_occur (D : Data q m t A C) (h : Nat) (h1 : 1 ≤ h) (ht : h ≤ t) (a y : Nat)
    (ha : a < q) (hy : y < m + 2) :
    ∃ c : PCell, c.ok q m ∧ Psi m A C h c = ray m a y := by
  have hm := D.hm
  have hqm := D.hqm
  have h0 : (0:Nat) < m := by omega
  by_cases y1 : y < m
  · obtain ⟨i, j, hi, hj, a1, a2⟩ := D.Asurj h 0 a 0 ht (by omega) (by omega) ha (by omega)
    have hx := D.Clt h 0 0 h1 ht h0 h0
    obtain ⟨l, hl, cl⟩ := D.Csurj h 0 (swap (C h 0 0) 0 y) h1 ht h0 (swap_lt m _ _ _ hx h0 y1)
    refine ⟨⟨i, j, 0, l⟩, ⟨hi, hj, h0, hl⟩, ?_⟩
    unfold Psi ray inner
    simp only [a1, a2, cl, h0, y1, ite_true, swap_swap]
  · obtain ⟨i, j, hi, hj, a1, a2⟩ := D.Asurj h 0 a m ht (by omega) (by omega) ha hqm
    obtain ⟨l, hl, cl⟩ := D.Csurj h 0 (y - m) h1 ht h0 (by omega)
    refine ⟨⟨i, j, 0, l⟩, ⟨hi, hj, h0, hl⟩, ?_⟩
    unfold Psi ray inner
    simp only [a1, a2, cl, y1, Nat.lt_irrefl, ite_false]

/-- **Theorem A (assembled).** -/
theorem theoremA (D : Data q m t A C) :
    (∀ h, 1 ≤ h → h ≤ t →
      (∀ c, c.ok q m → dot2 q m (Psi m A C h c) (Psi m A C h c) = 25) ∧
      (∀ c d, c.ok q m → d.ok q m → c.i = d.i → c.k = d.k → ¬ (c.j = d.j ∧ c.l = d.l) →
        dot2 q m (Psi m A C h c) (Psi m A C h d) = 0) ∧
      (∀ c d, c.ok q m → d.ok q m → c.j = d.j → c.l = d.l → ¬ (c.i = d.i ∧ c.k = d.k) →
        dot2 q m (Psi m A C h c) (Psi m A C h d) = 0) ∧
      (∀ c d, c.ok q m → d.ok q m → OnT m A c → OnT m A d → c ≠ d →
        dot2 q m (Psi m A C h c) (Psi m A C h d) = 0) ∧
      (∃ c d, c.ok q m ∧ d.ok q m ∧ dot2 q m (Psi m A C h c) (Psi m A C h d) = 15) ∧
      (∀ a y, a < q → y < m + 2 → ∃ c, c.ok q m ∧ Psi m A C h c = ray m a y)) ∧
    (∀ h h', 1 ≤ h → h ≤ t → 1 ≤ h' → h' ≤ t → h ≠ h' → ∀ c d, c.ok q m → d.ok q m → c ≠ d →
      dot2 q m (Psi m A C h c) (Psi m A C h d) *
      dot2 q m (Psi m A C h' c) (Psi m A C h' d) = 0) :=
  ⟨fun h h1 ht => ⟨A_norm D h h1 ht, A_row D h h1 ht, A_col D h h1 ht, A_idempotent D h h1 ht,
    A_nonclassical D h h1 ht, rays_occur D h h1 ht⟩,
   fun h h' h1 ht h1' ht' hh => A_orth D h h' h1 ht h1' ht' hh⟩
end

/-- Non-vacuity: the hypotheses of Theorem A hold for q = 5, m = 3, t = 2 (order 15). -/
def exA (h i j : Nat) : Nat := (i + (if h = 0 then 3 else h) * j) % 5
def exC (h k l : Nat) : Nat := (k + h * l) % 3

theorem example15 : Data 5 3 2 exA exC where
  hm := by decide
  hqm := by decide
  Alt := by intro h i j _ _ _; exact Nat.mod_lt _ (by decide)
  Clt := by intro h k l _ _ _ _; exact Nat.mod_lt _ (by decide)
  Arow := by
    intro h i j j' ht hi hj hj' hh
    have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    unfold exA at hh
    rcases this with h | h | h <;> subst h <;> simp at hh <;> omega
  Acol := by
    intro h i i' j ht hi hi' hj hh
    unfold exA at hh
    have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases this with h | h | h <;> subst h <;> simp at hh <;> omega
  Crow := by
    intro h k l l' h1 ht hk hl hl' hh
    unfold exC at hh
    have : h = 1 ∨ h = 2 := by omega
    rcases this with h | h <;> subst h <;> omega
  Ccol := by
    intro h k k' l h1 ht hk hk' hl hh
    unfold exC at hh
    have : h = 1 ∨ h = 2 := by omega
    rcases this with h | h <;> subst h <;> omega
  Aorth := by
    intro h h' i j i' j' ht ht' hne hi hj hi' hj' x y
    unfold exA at x y
    have a : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    have b : h' = 0 ∨ h' = 1 ∨ h' = 2 := by omega
    rcases a with a | a | a <;> rcases b with b | b | b <;> subst a <;> subst b <;>
      simp at x y hne <;> omega
  Asurj := by
    intro h h' a a' ht ht' hne ha ha'
    have key : ∀ h : Fin 3, ∀ h' : Fin 3, h ≠ h' → ∀ a : Fin 5, ∀ a' : Fin 5,
        ∃ i : Fin 5, ∃ j : Fin 5, exA h i j = a ∧ exA h' i j = a' := by decide
    obtain ⟨i, j, x, y⟩ := key ⟨h, by omega⟩ ⟨h', by omega⟩ (by simp [hne]) ⟨a, ha⟩ ⟨a', ha'⟩
    exact ⟨i, j, i.2, j.2, x, y⟩
  Corth := by
    intro h h' k l k' l' h1 ht h1' ht' hne hk hl hk' hl' x y
    unfold exC at x y
    have a : h = 1 ∨ h = 2 := by omega
    have b : h' = 1 ∨ h' = 2 := by omega
    rcases a with a | a <;> rcases b with b | b <;> subst a <;> subst b <;>
      simp at x y hne <;> omega
  Csurj := by
    intro h k y h1 ht hk hy
    have key : ∀ h : Fin 3, h.1 ≠ 0 → ∀ k : Fin 3, ∀ y : Fin 3, ∃ l : Fin 3, exC h k l = y := by
      decide
    obtain ⟨l, x⟩ := key ⟨h, by omega⟩ (by simp; omega) ⟨k, hk⟩ ⟨y, hy⟩
    exact ⟨l, l.2, x⟩

end MOQLS

#print axioms MOQLS.rvec_dot_zero
#print axioms MOQLS.switching_pair_iff
#print axioms MOQLS.switching_line_iff
#print axioms MOQLS.line_forces_latin
#print axioms MOQLS.switching_nonclassical
#print axioms MOQLS.T_row
#print axioms MOQLS.T_col
#print axioms MOQLS.rays_distinct
#print axioms MOQLS.theoremA
#print axioms MOQLS.example15
