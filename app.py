from flask import Flask, render_template, request, jsonify
import numpy as np
import math
import itertools

app = Flask(__name__)

# ============================================================
# VIGENERE CIPHER
# ============================================================
def vigenere_encrypt(plaintext, key):
    result = []
    key = key.upper()
    key_idx = 0
    for char in plaintext.upper():
        if char.isalpha():
            shift = ord(key[key_idx % len(key)]) - ord('A')
            encrypted = chr((ord(char) - ord('A') + shift) % 26 + ord('A'))
            result.append(encrypted)
            key_idx += 1
        else:
            result.append(char)
    return ''.join(result)

def vigenere_decrypt(ciphertext, key):
    result = []
    key = key.upper()
    key_idx = 0
    for char in ciphertext.upper():
        if char.isalpha():
            shift = ord(key[key_idx % len(key)]) - ord('A')
            decrypted = chr((ord(char) - ord('A') - shift) % 26 + ord('A'))
            result.append(decrypted)
            key_idx += 1
        else:
            result.append(char)
    return ''.join(result)

# ============================================================
# AFFINE CIPHER
# ============================================================
def gcd(a, b):
    while b:
        a, b = b, a % b
    return a

def mod_inverse(a, m):
    for i in range(1, m):
        if (a * i) % m == 1:
            return i
    return None

def affine_encrypt(plaintext, a, b):
    if gcd(a, 26) != 1:
        raise ValueError(f"'a' ({a}) harus koprima dengan 26. Nilai valid: 1,3,5,7,9,11,15,17,19,21,23,25")
    result = []
    for char in plaintext.upper():
        if char.isalpha():
            x = ord(char) - ord('A')
            encrypted = (a * x + b) % 26
            result.append(chr(encrypted + ord('A')))
        else:
            result.append(char)
    return ''.join(result)

def affine_decrypt(ciphertext, a, b):
    if gcd(a, 26) != 1:
        raise ValueError(f"'a' ({a}) harus koprima dengan 26. Nilai valid: 1,3,5,7,9,11,15,17,19,21,23,25")
    a_inv = mod_inverse(a, 26)
    if a_inv is None:
        raise ValueError(f"Invers modular dari {a} tidak ditemukan")
    result = []
    for char in ciphertext.upper():
        if char.isalpha():
            y = ord(char) - ord('A')
            decrypted = (a_inv * (y - b)) % 26
            result.append(chr(decrypted + ord('A')))
        else:
            result.append(char)
    return ''.join(result)

# ============================================================
# PLAYFAIR CIPHER
# ============================================================
def create_playfair_matrix(key):
    key = key.upper().replace('J', 'I')
    seen = []
    for ch in key:
        if ch.isalpha() and ch not in seen:
            seen.append(ch)
    for ch in 'ABCDEFGHIKLMNOPQRSTUVWXYZ':
        if ch not in seen:
            seen.append(ch)
    matrix = [seen[i*5:(i+1)*5] for i in range(5)]
    return matrix

def find_position(matrix, char):
    for r, row in enumerate(matrix):
        for c, col in enumerate(row):
            if col == char:
                return r, c
    return None, None

def prepare_playfair_text(text):
    text = text.upper().replace('J', 'I')
    text = ''.join(ch for ch in text if ch.isalpha())
    result = []
    i = 0
    while i < len(text):
        a = text[i]
        if i + 1 < len(text):
            b = text[i + 1]
            if a == b:
                result.append(a + 'X')
                i += 1
            else:
                result.append(a + b)
                i += 2
        else:
            result.append(a + 'X')
            i += 1
    return result

def playfair_encrypt(plaintext, key):
    matrix = create_playfair_matrix(key)
    pairs = prepare_playfair_text(plaintext)
    result = []
    for pair in pairs:
        r1, c1 = find_position(matrix, pair[0])
        r2, c2 = find_position(matrix, pair[1])
        if r1 == r2:
            result.append(matrix[r1][(c1+1)%5] + matrix[r2][(c2+1)%5])
        elif c1 == c2:
            result.append(matrix[(r1+1)%5][c1] + matrix[(r2+1)%5][c2])
        else:
            result.append(matrix[r1][c2] + matrix[r2][c1])
    return ''.join(result)

def playfair_decrypt(ciphertext, key):
    matrix = create_playfair_matrix(key)
    ciphertext = ciphertext.upper().replace('J', 'I')
    ciphertext = ''.join(ch for ch in ciphertext if ch.isalpha())
    pairs = [ciphertext[i:i+2] for i in range(0, len(ciphertext), 2)]
    result = []
    for pair in pairs:
        if len(pair) < 2:
            break
        r1, c1 = find_position(matrix, pair[0])
        r2, c2 = find_position(matrix, pair[1])
        if r1 == r2:
            result.append(matrix[r1][(c1-1)%5] + matrix[r2][(c2-1)%5])
        elif c1 == c2:
            result.append(matrix[(r1-1)%5][c1] + matrix[(r2-1)%5][c2])
        else:
            result.append(matrix[r1][c2] + matrix[r2][c1])
    return ''.join(result)

# ============================================================
# HILL CIPHER
# ============================================================
def hill_encrypt(plaintext, key_matrix):
    n = len(key_matrix)
    text = ''.join(ch for ch in plaintext.upper() if ch.isalpha())
    while len(text) % n != 0:
        text += 'X'
    result = []
    for i in range(0, len(text), n):
        block = [ord(text[i+j]) - ord('A') for j in range(n)]
        encrypted = [(sum(key_matrix[r][c] * block[c] for c in range(n))) % 26 for r in range(n)]
        result.extend([chr(x + ord('A')) for x in encrypted])
    return ''.join(result)

def matrix_mod_inverse(matrix, mod):
    n = len(matrix)
    # Compute determinant
    if n == 2:
        det = (matrix[0][0]*matrix[1][1] - matrix[0][1]*matrix[1][0]) % mod
    else:
        raise ValueError("Hanya mendukung matriks 2x2 untuk dekripsi")
    det_inv = mod_inverse(det, mod)
    if det_inv is None:
        raise ValueError(f"Determinan {det} tidak memiliki invers mod {mod}. Gunakan matriks kunci yang berbeda.")
    if n == 2:
        adj = [[matrix[1][1], -matrix[0][1]], [-matrix[1][0], matrix[0][0]]]
        inv = [[(adj[r][c] * det_inv) % mod for c in range(n)] for r in range(n)]
    return inv

def hill_decrypt(ciphertext, key_matrix):
    n = len(key_matrix)
    inv_matrix = matrix_mod_inverse(key_matrix, 26)
    text = ''.join(ch for ch in ciphertext.upper() if ch.isalpha())
    result = []
    for i in range(0, len(text), n):
        if i + n > len(text):
            break
        block = [ord(text[i+j]) - ord('A') for j in range(n)]
        decrypted = [(sum(inv_matrix[r][c] * block[c] for c in range(n))) % 26 for r in range(n)]
        result.extend([chr(x + ord('A')) for x in decrypted])
    return ''.join(result)

# ============================================================
# ENIGMA CIPHER (simplified 3-rotor Enigma)
# ============================================================
ROTOR_I   = "EKMFLGDQVZNTOWYHXUSPAIBRCJ"
ROTOR_II  = "AJDKSIRUXBLHWTMCQGZNPYFVOE"
ROTOR_III = "BDFHJLCPRTXVZNYEIWGAKMUSQO"
REFLECTOR_B = "YRUHQSLDPXNGOKMIEBFZCWVJAT"

ROTOR_NOTCH = {'I': 'Q', 'II': 'E', 'III': 'V'}

def enigma_encrypt_decrypt(text, rotor_order, ring_settings, initial_positions, plugboard_pairs):
    rotors = {'I': ROTOR_I, 'II': ROTOR_II, 'III': ROTOR_III}
    selected = [rotors[r] for r in rotor_order]
    notches = [ROTOR_NOTCH[r] for r in rotor_order]
    ring = [ord(r) - ord('A') for r in ring_settings.upper()]
    pos = [ord(p) - ord('A') for p in initial_positions.upper()]
    
    # Build plugboard
    plug = {chr(i+65): chr(i+65) for i in range(26)}
    for pair in plugboard_pairs.upper().split():
        if len(pair) == 2:
            plug[pair[0]] = pair[1]
            plug[pair[1]] = pair[0]
    
    result = []
    for ch in text.upper():
        if not ch.isalpha():
            result.append(ch)
            continue
        
        # Step rotors (double stepping)
        if chr(pos[1] + 65) == notches[1]:
            pos[0] = (pos[0] + 1) % 26
            pos[1] = (pos[1] + 1) % 26
        elif chr(pos[2] + 65) == notches[2]:
            pos[1] = (pos[1] + 1) % 26
        pos[2] = (pos[2] + 1) % 26
        
        # Plugboard in
        c = plug[ch]
        x = ord(c) - ord('A')
        
        # Through rotors right to left
        for i in range(2, -1, -1):
            offset = (pos[i] - ring[i]) % 26
            idx = (x + offset) % 26
            x = (ord(selected[i][idx]) - ord('A') - offset + 26) % 26
        
        # Reflector
        x = ord(REFLECTOR_B[x]) - ord('A')
        
        # Through rotors left to right
        for i in range(3):
            offset = (pos[i] - ring[i]) % 26
            idx = (x + offset) % 26
            back = selected[i].index(chr(idx + ord('A')))
            x = (back - offset + 26) % 26
        
        # Plugboard out
        out = plug[chr(x + ord('A'))]
        result.append(out)
    
    return ''.join(result)

# ============================================================
# ROUTES
# ============================================================
@app.route('/')
def index():
    return render_template('index.html')

@app.route('/encrypt', methods=['POST'])
def encrypt():
    data = request.json
    cipher = data.get('cipher')
    text = data.get('text', '')
    
    try:
        if cipher == 'vigenere':
            key = data.get('key', '')
            if not key or not key.isalpha():
                return jsonify({'error': 'Kunci harus berupa huruf alfabet'}), 400
            result = vigenere_encrypt(text, key)
            
        elif cipher == 'affine':
            a = int(data.get('a', 1))
            b = int(data.get('b', 0))
            result = affine_encrypt(text, a, b)
            
        elif cipher == 'playfair':
            key = data.get('key', '')
            if not key:
                return jsonify({'error': 'Kunci tidak boleh kosong'}), 400
            result = playfair_encrypt(text, key)
            
        elif cipher == 'hill':
            matrix_str = data.get('matrix', '[[3,3],[2,5]]')
            import json
            matrix = json.loads(matrix_str)
            result = hill_encrypt(text, matrix)
            
        elif cipher == 'enigma':
            rotor_order = data.get('rotor_order', 'I II III').split()
            ring_settings = data.get('ring_settings', 'AAA')
            initial_positions = data.get('initial_positions', 'AAA')
            plugboard_pairs = data.get('plugboard_pairs', '')
            result = enigma_encrypt_decrypt(text, rotor_order, ring_settings, initial_positions, plugboard_pairs)
        else:
            return jsonify({'error': 'Cipher tidak dikenal'}), 400
            
        return jsonify({'result': result})
    except Exception as e:
        return jsonify({'error': str(e)}), 400

@app.route('/decrypt', methods=['POST'])
def decrypt():
    data = request.json
    cipher = data.get('cipher')
    text = data.get('text', '')
    
    try:
        if cipher == 'vigenere':
            key = data.get('key', '')
            if not key or not key.isalpha():
                return jsonify({'error': 'Kunci harus berupa huruf alfabet'}), 400
            result = vigenere_decrypt(text, key)
            
        elif cipher == 'affine':
            a = int(data.get('a', 1))
            b = int(data.get('b', 0))
            result = affine_decrypt(text, a, b)
            
        elif cipher == 'playfair':
            key = data.get('key', '')
            if not key:
                return jsonify({'error': 'Kunci tidak boleh kosong'}), 400
            result = playfair_decrypt(text, key)
            
        elif cipher == 'hill':
            matrix_str = data.get('matrix', '[[3,3],[2,5]]')
            import json
            matrix = json.loads(matrix_str)
            result = hill_decrypt(text, matrix)
            
        elif cipher == 'enigma':
            rotor_order = data.get('rotor_order', 'I II III').split()
            ring_settings = data.get('ring_settings', 'AAA')
            initial_positions = data.get('initial_positions', 'AAA')
            plugboard_pairs = data.get('plugboard_pairs', '')
            result = enigma_encrypt_decrypt(text, rotor_order, ring_settings, initial_positions, plugboard_pairs)
        else:
            return jsonify({'error': 'Cipher tidak dikenal'}), 400
            
        return jsonify({'result': result})
    except Exception as e:
        return jsonify({'error': str(e)}), 400

if __name__ == '__main__':
    app.run(debug=True, port=5000)