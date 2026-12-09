from itertools import product
BASE='https://brams.aeronomie.be/downloader.php'
STATIONS=['BEGENT','BEHASS','BEHUMA','BELEUV','BELIEG','BEOUDS']
def sources():
    for day, st in product((10,11,14,15),STATIONS):
        yield day,st,f'{BASE}?type=wav&system={st}_SYS001&year=2026&month=08&day={day}&hours=01&minutes=05'
